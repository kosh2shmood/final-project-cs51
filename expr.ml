(* 
                         CS 51 Final Project
                        MiniML -- Expressions
*)

(*......................................................................
  Abstract syntax of MiniML expressions 
 *)

type unop =
  | Negate
;;
    
type binop =
  | Plus
  | Minus
  | Times
  | Equals
  | LessThan
;;

type varid = string ;;
  
type expr =
  | Var of varid                         (* variables *)
  | Num of int                           (* integers *)
  | Bool of bool                         (* booleans *)
  | Unop of unop * expr                  (* unary operators *)
  | Binop of binop * expr * expr         (* binary operators *)
  | Conditional of expr * expr * expr    (* if then else *)
  | Fun of varid * expr                  (* function definitions *)
  | Let of varid * expr * expr           (* local naming *)
  | Letrec of varid * expr * expr        (* recursive local naming *)
  | Raise                                (* exceptions *)
  | Unassigned                           (* (temporarily) unassigned *)
  | App of expr * expr                   (* function applications *)
;;
  
(*......................................................................
  Manipulation of variable names (varids) and sets of them
 *)

(* varidset -- Sets of varids *)
module SS = Set.Make (struct
                       type t = varid
                       let compare = String.compare
                     end ) ;;

type varidset = SS.t ;;

(* same_vars varids1 varids2 -- Tests to see if two `varid` sets have
   the same elements (for testing purposes) *)
let same_vars : varidset -> varidset -> bool =
  SS.equal;;

(* vars_of_list varids -- Generates a set of variable names from a
   list of `varid`s (for testing purposes) *)
let vars_of_list : string list -> varidset =
  SS.of_list ;;
  
(* free_vars exp -- Returns the set of `varid`s corresponding to free
   variables in `exp` *)
let rec free_vars (exp : expr) : varidset =
  match exp with 
  | Num x_ -> SS.empty
  | Var x -> SS.singleton x
  | Unop (n_, expr1) -> free_vars expr1 
  | Binop (_, expr1, expr2)
  | App (expr1, expr2) ->
      SS.union (free_vars expr1) (free_vars expr2)
  | Conditional (expr1, expr2, expr3) ->
      SS.union (free_vars expr1) (SS.union (free_vars expr2) (free_vars expr3))
  | Fun (x, body) -> SS.remove x (free_vars body)
  | Let (v, expr1, expr2) -> 
      SS.union (SS.remove v (free_vars expr2)) (free_vars expr1)    
  | Letrec (v, expr1, expr2) ->
      SS.union (SS.remove v (free_vars expr1)) (SS.remove v (free_vars expr2))
  (* raise, bool, unassigned *)
  | _ -> SS.empty ;;
  
(* new_varname () -- Returns a freshly minted `varid` with prefix
   "var" and a running counter a la `gensym`. Assumes no other
   variable names use the prefix "var". (Otherwise, they might
   accidentally be the same as a generated variable name.) *)

let new_varname : unit -> varid =
  let counter = ref 0 in
  fun () ->
    let v = "var" ^ string_of_int !counter in
    counter := !counter + 1;
    v
;;

(*......................................................................
  Substitution 

  Substitution of expressions for free occurrences of variables is the
  cornerstone of the substitution model for functional programming
  semantics.
 *)

(* subst var_name repl exp -- Return the expression `exp` with `repl`
   substituted for free occurrences of `var_name`, avoiding variable
   capture *)
let rec subst (var_name : varid) (repl : expr) (exp : expr) : expr =
  match exp with 
  | Num _ | Bool _ | Raise | Unassigned -> exp
  | Var x -> if x = var_name then repl else exp
  | Unop (neg, expr1) -> Unop (neg, subst var_name repl expr1)
  | Binop (bin, expr1, expr2) -> 
      Binop (bin, subst var_name repl expr1, subst var_name repl expr2)
  | Conditional (expr1, expr2, expr3) -> 
      Conditional (subst var_name repl expr1, subst var_name repl expr2, 
                  subst var_name repl expr3)
  | App (expr1, expr2) -> 
      App (subst var_name repl expr1, subst var_name repl expr2)
  | Fun (v, expr1) ->
      if v = var_name 
        then exp
      else if SS.mem v (free_vars repl) 
        then let z = new_varname () in
        let expr1_new = subst var_name repl (subst v (Var z) expr1) in
        Fun (z, expr1_new)
      else Fun (v, subst var_name repl expr1)
  | Let (v, expr1, expr2) -> 
      if v = var_name
        then Let (v, subst var_name repl expr1, expr2)    
      else let expr1_new = subst var_name repl expr1 in 
        if SS.mem v (free_vars repl)
          then let z = new_varname () in
          let expr2_new = subst var_name repl (subst v (Var z) expr2) in
          Let (z, expr1_new, expr2_new)
        else Let (v, expr1_new, subst var_name repl expr2)
  | Letrec (v, expr1, expr2) ->
      if v = var_name 
        then exp
      else if SS.mem v (free_vars repl) then
        let z = new_varname () in
        let expr1_renamed = subst v (Var z) expr1 in
        let expr2_renamed = subst v (Var z) expr2 in
        let expr1_new = subst var_name repl expr1_renamed in
        let expr2_new = subst var_name repl expr2_renamed in
        Letrec (z, expr1_new, expr2_new)
      else
        let expr1_new = subst var_name repl expr1 in
        let expr2_new = subst var_name repl expr2 in
        Letrec (v, expr1_new, expr2_new) ;;

(*......................................................................
  String representations of expressions
 *)
   
(* exp_to_concrete_string exp -- Returns a string representation of
   the concrete syntax of the expression `exp` *)
let rec exp_to_concrete_string (exp : expr) : string =
  match exp with
  | Var x -> x
  | Num x -> string_of_int x
  | Bool x -> string_of_bool x
  | Unop (un_, expr) -> "~-" ^ exp_to_concrete_string expr 
  | Binop (bin, expr1, expr2) -> 
      let bin_str = 
        match bin with
        | Plus -> "+" 
        | Minus -> "-"
        | Times -> "*"
        | Equals -> "="
        | LessThan -> "<" in
      exp_to_concrete_string expr1 ^ bin_str ^ exp_to_concrete_string expr2 
  | Conditional (expr1, expr2, expr3) -> 
      "if" ^ " " ^ exp_to_concrete_string expr1 ^ " " ^ 
        "then" ^ " " ^ exp_to_concrete_string expr2 ^ " " ^
      "else" ^ " " ^ exp_to_concrete_string expr3
  | Fun (v, expr) -> v ^ exp_to_concrete_string exp
  | Let (v, expr1, expr2) -> 
      "let" ^ " " ^ v ^ " " ^ "equal" ^ " " ^ exp_to_concrete_string expr1 ^ " " ^ 
      "in" ^ " " ^ exp_to_concrete_string expr2     
  | Letrec (v, expr1, expr2) -> 
      "let recursive" ^ " " ^ v ^ " " ^ "equal" ^ " " ^ 
      exp_to_concrete_string expr1 ^ " " ^ "in" ^ " " ^
      exp_to_concrete_string expr2        
  | Raise -> "raise"               
  | Unassigned -> "unassigned" 
  | App (expr1, expr2) -> 
      "apply" ^ " " ^ exp_to_concrete_string expr1 ^ " " ^ "to" ^ " " ^
      exp_to_concrete_string expr2 ;;

(* exp_to_abstract_string exp -- Return a string representation of the
   abstract syntax of the expression `exp` *)
let rec exp_to_abstract_string (exp : expr) : string =
  match exp with
  | Var x -> "Var(" ^ x ^ ")"
  | Num x -> "Num(" ^ string_of_int x ^ ")"
  | Bool x -> "Bool(" ^ string_of_bool x ^ ")"
  | Unop (un_, expr) -> "Unop(Negate, " ^ exp_to_abstract_string expr ^ ")"
  | Binop (bin, expr1, expr2) -> 
      let bin_str = 
        match bin with
        | Plus -> "Plus" 
        | Minus -> "Minus"
        | Times -> "Times"
        | Equals -> "Equals"
        | LessThan -> "LessThan" in
      "Binop(" ^ bin_str ^ ", " ^ exp_to_abstract_string expr1 ^ ", " ^ 
                                  exp_to_abstract_string expr2 ^ ")"
  | Conditional (expr1, expr2, expr3) -> 
      "Conditional(" ^ exp_to_abstract_string expr1 ^ ", " ^ 
                       exp_to_abstract_string expr2 ^ ", " ^ 
                       exp_to_abstract_string expr3 ^ ")"
  | Fun (v, expr) -> "Fun(" ^ v ^ ", " ^ exp_to_abstract_string expr ^ ")"
  | Let (v, expr1, expr2) ->
      "Let(" ^ v ^ ", " ^ exp_to_abstract_string expr1 ^ ", " ^ 
                          exp_to_abstract_string expr2 ^ ")"
  | Letrec (v, expr1, expr2) ->
      "Letrec(" ^ v ^ ", " ^ exp_to_abstract_string expr1 ^ ", " ^ 
                             exp_to_abstract_string expr2 ^ ")"
  | Raise -> "Raise"
  | Unassigned -> "Unassigned"
  | App (expr1, expr2) ->
      "App(" ^ exp_to_abstract_string expr1 ^ ", " ^ 
               exp_to_abstract_string expr2 ^ ")" ;;
