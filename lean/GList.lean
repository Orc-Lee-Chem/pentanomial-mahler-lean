namespace Graeffe
def addL : List Int → List Int → List Int
 | [],y => y
 | x,[] => x
 | a::x,b::y => (a+b)::addL x y
def mulL : List Int → List Int → List Int
 | [],_ => []
 | a::x,y => addL (y.map (a*·)) (0::mulL x y)
def splitL : List Int → List Int × List Int
 | [] => ([],[])
 | a::x => let z := splitL x; (a::z.2,z.1)
def stepL (l : List Int) : List Int :=
 let p := splitL l
 addL (mulL p.1 p.1) (0::(mulL p.2 p.2).map (-·))
def iterL : Nat → List Int → List Int
 | 0,l => l
 | k+1,l => iterL k (stepL l)
def initL (n : Nat) : List Int :=
 [1] ++ List.replicate (n-2) 0 ++ [-1,-1,-1] ++ List.replicate (n-2) 0 ++ [1]
def heightL : List Int → Nat
 | [] => 0
 | i::l => i.natAbs + heightL l

def lowCheck (n k a b : Nat) : Prop :=
 let v := iterL k (initL n)
 2^v.length*a^(2^k) < heightL v*b^(2^k)
def highCheck (n k a b : Nat) : Prop :=
 heightL (iterL k (initL n))*b^(2^k) < a^(2^k)
instance (n k a b : Nat) : Decidable (lowCheck n k a b) := by unfold lowCheck; infer_instance
instance (n k a b : Nat) : Decidable (highCheck n k a b) := by unfold highCheck; infer_instance

theorem init_formula (n : Nat) (h : 2 ≤ n) : n-2+2=n := Nat.sub_add_cancel h

end Graeffe
