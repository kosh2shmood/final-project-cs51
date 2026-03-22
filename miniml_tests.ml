open CS51Utils ;;       
open Absbook ;;        
open Expr ;;
open Evaluation ;;
module Ev = Evaluation ;;
module En = Evaluation.Env ;;

(*helper func*)
let parse (s : string) : expr = Miniml.str_to_exp (s ^ " ;;") ;;

let exp_to_abstract_string_tests () =
  let t input expected msg =
    unit_test (exp_to_abstract_string (parse input) = expected) msg in
  t "3" "Num(3)" "abstract num";
  t "true" "Bool(true)" "abstract bool";
  t "x" "Var(x)" "abstract var";
  t "~-3" "Unop(Negate, Num(3))" "abstract unary";
  t "3 + 4" "Binop(Plus, Num(3), Num(4))" "abstract binop";
  t "if x then 1 else 0" "Conditional(Var(x), Num(1), Num(0))" "abstract cond";
  t "fun y -> y + 1" "Fun(y, Binop(Plus, Var(y), Num(1)))" "abstract fun";
  t "let z = 2 in z" "Let(z, Num(2), Var(z))" "abstract let";
  t "f 3" "App(Var(f), Num(3))" "abstract app";
  t "let rec f = fun n -> n in f 0" 
    "Letrec(f, Fun(n, Var(n)), App(Var(f), Num(0)))" "abstract letrec";
  t "raise" "Raise" "abstract raise";
  t "let rec z = 0 in z" "Letrec(z, Num(0), Var(z))" "abstract letrec recursion" ;;

let free_vars_tests () =
  let set strs = vars_of_list strs in
  let fv s = free_vars (parse s) in
  unit_test (same_vars (fv "x + y") (set ["x";"y"])) "fv two vars";
  unit_test (same_vars (fv "let x = 3 in y + x") (set ["y"])) "fv let binding";
  unit_test (same_vars (fv "fun x -> x + y") (set ["y"])) "fv fun binder";
  unit_test (same_vars (fv "let rec f = fun n -> f n in g 3") (set ["g"])) 
             "fv letrec";
  unit_test (same_vars (fv "if a then b else c") (set ["a";"b";"c"])) "fv cond";
  unit_test (same_vars (fv "3") (set [])) "fv literal" ;;

let subst_tests () =
  let e s = parse s in
  let same a b = 
    exp_to_abstract_string a = exp_to_abstract_string b in
  unit_test (same (subst "x" (Num 3) (e "x + 1")) (e "3 + 1")) "subst simple";
  unit_test (same (subst "z" (Var "y") (e "let z = 1 in z + y")) (e "let z = 1 in z + y"))      
            "subst capture-avoidance in let";
  unit_test (same (subst "y" (Var "x") (e "fun x -> y + x")) (e "fun var0 -> x + var0"))
            "subst capture avoidance in fun" ;;

(* helpers for eval tests*)
let eval_s_expr s = match eval_s (parse s) (En.empty ()) with
  | En.Val v -> v
  | _ -> failwith "eval_s returned closure"

let eval_d_expr s = eval_d (parse s) (En.empty ())

let eval_l_expr s = eval_l (parse s) (En.empty ())

let eval_s_tests () =
  let t s expected msg =
    unit_test (exp_to_concrete_string (eval_s_expr s) = expected) msg in
  t "3" "3" "eval_s literal";
  t "3 + 4" "7" "eval_s binop";
  t "let x = 1 in x + 2" "3" "eval_s let";
  t "~-7" "-7" "eval_s unary negate";
  t "if true then 1 else 0" "1" "eval_s conditional true";
  t "if false then 1 else 0" "0" "eval_s conditional false";
  t "(fun x -> x + 1) 4"   "5" "eval_s fun / app";
  unit_test
    (try 
      let _ = eval_s_expr "3 4" in false
     with 
       Evaluation.EvalError _ -> true)
    "eval_s cannot apply non func" ;;

let env_module_tests () =
  let env0 = En.empty () in
  let env1 = En.extend env0 "x" (ref (En.Val (Num 5))) in
  unit_test (En.value_to_string (En.lookup env1 "x") = "5") "lookup finds x";
  unit_test 
    (try 
      let _ = En.lookup env1 "y" in false
     with 
       EvalError _ -> true)       
    "lookup unbound var";
  let env2 = En.extend env1 "x" (ref (Env.Val (Num 7))) in
  unit_test (En.value_to_string (En.lookup env2 "x") = "7") 
            "extend shadows old binding";
  let clos = En.close (parse "fun y -> x + y") env2 in
  unit_test
    (match clos with
     | Closure _ -> true 
     | _ -> false) 
    "close produces closure";;

let eval_d_tests () =
  let v s = Env.value_to_string (eval_d_expr s) in
  unit_test (v "let x = 1 in let x = 2 in x" = "2") "dynamic shadows inner";
  unit_test (v "let x = 1 in let f = fun y -> x + y in let x = 2 in f 3" = "5")
            "dynamic scope example";
  unit_test (v "let rec add1 = fun n -> if n = 0 then 0 else 1 + add1 (n-1) in add1 3" = "3")
            "dynamic recursive add1";
  unit_test (v "~-8" = "-8") "dynamic unary negate";
  unit_test (v "if true then 2 else 3" = "2") "dynamic conditional";
  unit_test
    (try 
      let _ = eval_d_expr "3 4" in false
     with 
       Evaluation.EvalError _ -> true)
    "dynamic cannot apply non func" ;;

let eval_l_tests () =
  let v s = Env.value_to_string (eval_l_expr s) in
  unit_test (v "let x = 1 in let x = 2 in x" = "2") "lexical simple shadow";
  unit_test (v "let x = 1 in let f = fun y -> x + y in let x = 2 in f 3" = "4")
            "lexical scope example 1";
  unit_test (v "let rec fact = fun n -> if n = 0 then 1 else n * fact (n - 1) in fact 4" = "24")
            "lexical recursive factorial 4";
  unit_test (v "~-9" = "-9") "lexical unary negate";
  unit_test (v "if false then 2 else 3" = "3") "lexical conditional";
  unit_test (v "(fun x -> x + 1) 4" = "5") "lexical fun/app";
  unit_test (v "let x = 1 in let f = fun y -> x + y in (let x = 2 in f 3)" = "4") 
             "lexical captured env";
  unit_test
    (try 
      let _ = eval_l_expr "3 4" in false
     with 
       Evaluation.EvalError _ -> true)
    "lexical cannot apply non func" ;;

let test () =
  exp_to_abstract_string_tests ();
  free_vars_tests ();
  subst_tests ();
  eval_s_tests ();
  env_module_tests ();
  eval_d_tests ();
  eval_l_tests () ;;

let _ = test () ;;
