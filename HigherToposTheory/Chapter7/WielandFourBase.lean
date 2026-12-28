module

public import HigherToposTheory.Chapter7.WielandMixApplication

/-!
# Four face evaluations in the mixed comparison

Choose the outer cut and two inner cuts. The increasing enumeration
of each outer face lifts the corresponding inner faces to subsets
of the original simplex.
-/

@[expose] public section
open CategoryTheory
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourFace
open SimplicialEilenbergMacLane SimplicialSteenrod
noncomputable section
variable {n p q N r s t : ℕ} {m : SimplexCategory}

abbrev Face (N : ℕ) := Finset (Fin (N+1))
abbrev Co (n : ℕ) (m : SimplexCategory) := (⦋n⦌ ⟶ m) → ZMod 2

/-- Read one factor, discarding faces of the wrong dimension. -/
def leaf (a : Co n m) (β : ⦋N⦌ ⟶ m) (U : Face N) : ZMod 2 :=
  if h : U.card = n+1 then a (faceOfFinset U h ≫ β) else 0

/-- Move a subface back into the original simplex. -/
def liftFace (S : Face N) (h : S.card = p+1) (U : Face p) : Face N :=
  U.map (S.orderEmbOfFin h).toEmbedding

/-- The two factors determined by a single inner cut. -/
def pairTerm (s : ℕ) (a b : Co n m) (β : ⦋N⦌ ⟶ m)
    (S : Face N) (h : S.card = p+1) (J : Face p) : ZMod 2 :=
  if J.card = s+1 ∧ (evenFaceSet J).card = n+1 then
    leaf a β (liftFace S h (evenFaceSet J)) * leaf b β (liftFace S h (oddFaceSet J))
  else 0

/-- The sum over the three cuts, with four factors in each summand. -/
def flat (hr : p+q = N+r) (s t : ℕ) (a b c d : Co n m) (β : ⦋N⦌ ⟶ m) : ZMod 2 :=
  ∑ I : Face N, if h : I.card = r+1 ∧ (evenFaceSet I).card = p+1 then
    ∑ J : Face p, ∑ K : Face q,
      pairTerm s a b β (evenFaceSet I) h.2 J *
      pairTerm t c d β (oddFaceSet I) (card_oddFaceSet_of_card_evenFaceSet hr h.1 h.2) K
  else 0

/-- A nested operation with the two instability bounds imposed. -/
def nested (i j k : ℕ) (h : n+i+(n+j) = N+k) (c : Co n m) : Co N m :=
  if i ≤ n ∧ j ≤ n then flat h (n-i) (n-j) c c c c else 0

/-- The diagonal term, including the outer instability bound. -/
def diagonal (b s : ℕ) (c : Co n m) : Co (n+b+2) m :=
  if h : s ≤ n ∧ n-s ≤ b+2 ∧ b+2-(n-s) ≤ n+(n-s) then
    flat (p := n+(n-s)) (q := n+(n-s)) (r := n+(n-s)-(b+2-(n-s)))
      (by omega) s s c c c c
  else 0

/-- Both orders of one mixed term. -/
def pair (u : MixPair n N) (c : Co n m) : Co (N+1) m :=
  nested u.i u.j u.k u.balance c + nested u.j u.i u.k (by have := u.balance; omega) c

end
end HigherToposTheory.WielandTower.FourFace
