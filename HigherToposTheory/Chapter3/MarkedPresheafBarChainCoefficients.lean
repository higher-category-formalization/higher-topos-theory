module

public import HigherToposTheory.Chapter3.MarkedPresheafBarNativeChains
public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
import all HigherToposTheory.Chapter3.MarkedPresheafBarPointwiseChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}

private def finFamilySucc {n : ℕ} (P : Fin (n + 1) → Type u) :
    (∀ i, P i) ≃ P 0 × (∀ j : Fin n, P j.succ) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _f := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
  right_inv _ := rfl

/-- The successive enriched Hom values of a fixed sequence of labels in
a specified vertical simplicial degree. -/
abbrev markedBarConsecutiveArrows (d : SimplexCategoryᵒᵖ) {n : ℕ} (b : Fin (n + 1) → B) :=
  ∀ i : Fin n, (b i.castSucc ⟶[SSet.{u}] b i.succ).obj d

/-- In each vertical degree the coefficients of the free marked bar
are the successive original label arrows and the final original value. -/
def markedBarChainCoefficientEquiv (F : MarkedSimplicialPresheafDiagram B)
    (d : SimplexCategoryᵒᵖ) (n : ℕ) (b : Fin (n + 1) → B) :
    (markedBarChain F n b).obj.obj d ≃
      markedBarConsecutiveArrows d b × (F.diagram.presheaf.value (b (Fin.last n))).obj d := by
  induction n with
  | zero =>
    exact
      { toFun v := (fun j ↦ Fin.elim0 j, v)
        invFun p := p.2
        left_inv _ := rfl
        right_inv p := Prod.ext (funext fun j ↦ Fin.elim0 j) rfl }
  | succ n ih =>
    let c : Fin (n + 1) → B := b ∘ Fin.succ
    let Q := (b 0 ⟶[SSet.{u}] b 1).obj d
    let V := (F.diagram.presheaf.value (b (Fin.last (n + 1)))).obj d
    let P (i : Fin (n + 1)) := (b i.castSucc ⟶[SSet.{u}] b i.succ).obj d
    let e := finFamilySucc P
    have h : (markedBarChain F n c).obj.obj d ≃ (∀ i : Fin n, P i.succ) × V := ih c
    change (Q × (markedBarChain F n c).obj.obj d) ≃ (∀ i, P i) × V
    exact
      { toFun p := (e.symm (p.1, (h p.2).1), (h p.2).2)
        invFun p := ((e p.1).1, h.symm ((e p.1).2, p.2))
        left_inv p := by
          rcases p with ⟨a, v⟩
          change (((e (e.symm (a, (h v).1))).1,
            h.symm ((e (e.symm (a, (h v).1))).2, (h v).2))) = (a, v)
          rw [Equiv.apply_symm_apply]
          exact Prod.ext rfl ((h.symm_apply_apply v))
        right_inv p := by
          rcases p with ⟨a, v⟩
          change (e.symm ((e a).1, (h (h.symm ((e a).2, v))).1),
            (h (h.symm ((e a).2, v))).2) = (a, v)
          rw [Equiv.apply_symm_apply]
          exact Prod.ext (e.symm_apply_apply a) rfl }


/-- The actual vertical operator on a coefficient acts on each original
successive edge and on the final value. -/
theorem markedBarChainCoefficientEquiv_naturality (F : MarkedSimplicialPresheafDiagram B)
    {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e) (n : ℕ) (b : Fin (n + 1) → B)
    (a : (markedBarChain F n b).obj.obj d) :
    markedBarChainCoefficientEquiv F e n b ((markedBarChain F n b).obj.map k a) =
      ((fun i ↦ (b i.castSucc ⟶[SSet.{u}] b i.succ).map k
        ((markedBarChainCoefficientEquiv F d n b a).1 i)),
        (F.diagram.presheaf.value (b (Fin.last n))).map k
          (markedBarChainCoefficientEquiv F d n b a).2) := by
  induction n with
  | zero =>
    exact Prod.ext (funext fun j ↦ Fin.elim0 j) rfl
  | succ n ih =>
    let c : Fin (n + 1) → B := b ∘ Fin.succ
    change (b 0 ⟶[SSet.{u}] b 1).obj d × (markedBarChain F n c).obj.obj d at a
    let V := F.diagram.presheaf.value (b (Fin.last (n + 1)))
    let hd := markedBarChainCoefficientEquiv F d n c
    let he := markedBarChainCoefficientEquiv F e n c
    have h := ih c a.2
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rfl
      · exact congrFun (congrArg Prod.fst h) j
    · exact congrArg (fun p : markedBarConsecutiveArrows e c × V.obj e ↦ p.2) h

variable (d : SimplexCategoryᵒᵖ) (n : ℕ)

private def labelChainOfSuccessors (b : Fin (n + 1) → B) (p : markedBarConsecutiveArrows d b) :
    ComposableArrows (degreeCat B d) n :=
  ComposableArrows.mkOfObjOfMapSucc (fun i ↦ (show degreeCat B d from b i)) (fun i ↦ p i)

private theorem labelChainOfSuccessors_obj (b : Fin (n + 1) → B)
    (p : markedBarConsecutiveArrows d b) (i : Fin (n + 1)) :
    (labelChainOfSuccessors d n b p).obj i = b i :=
  ComposableArrows.mkOfObjOfMapSucc_obj _ _ _

private theorem labelChainOfSuccessors_map (b : Fin (n + 1) → B)
    (p : markedBarConsecutiveArrows d b) (i : Fin n) :
    (labelChainOfSuccessors d n b p).map (homOfLE (Fin.castSucc_le_succ i)) = p i :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i.val i.isLt

/-- A composable chain in the original labels is equivalent to its vertices
and successive original arrows. -/
def markedBarLabelChainEquiv :
    ComposableArrows (degreeCat B d) n ≃
      (Σ b : Fin (n + 1) → B, markedBarConsecutiveArrows d b) where
  toFun a := ⟨fun i ↦ a.obj i, fun i ↦ a.map (homOfLE (Fin.castSucc_le_succ i))⟩
  invFun a := labelChainOfSuccessors d n a.1 a.2
  left_inv a := by
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact ComposableArrows.mkOfObjOfMapSucc_map_succ (fun i ↦ a.obj i) _ i hi
  right_inv a := by
    rcases a with ⟨b, p⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext i
    exact labelChainOfSuccessors_map d n b p i


private def prodRotate (A B C : Type u) : A × (B × C) ≃ B × (A × C) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)

private abbrev markedBarFinalPair (F : MarkedSimplicialPresheafDiagram B) (x : B)
    (b : Fin (n + 1) → B) :=
  (x ⟶[SSet.{u}] b 0).obj d × (F.diagram.presheaf.value (b (Fin.last n))).obj d

private def markedBarCoefficientPack (F : MarkedSimplicialPresheafDiagram B) (x : B) :
    (Σ k : (Σ b : Fin (n + 1) → B, markedBarConsecutiveArrows d b), markedBarFinalPair d n F x k.1) ≃
      Σ b : Fin (n + 1) → B, (markedEvaluatedBarChain F x n b).obj.obj d :=
  (Equiv.sigmaAssoc fun b _ ↦ markedBarFinalPair d n F x b).trans
    (Equiv.sigmaCongrRight fun b ↦
      (Equiv.sigmaEquivProd _ _).trans ((prodRotate _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (markedBarChainCoefficientEquiv F d n b).symm)))

/-- Native bar chains are equivalent to the coefficients of the original
free marked bar at each vertical degree. -/
def markedBarNativeChainCoefficientEquiv (F : MarkedSimplicialPresheafDiagram B) (x : B) :
    MarkedBarNativeChain F x d n ≃
      Σ b : Fin (n + 1) → B, (markedEvaluatedBarChain F x n b).obj.obj d :=
  (Equiv.sigmaCongrLeft (β := fun k ↦ markedBarFinalPair d n F x k.1) (markedBarLabelChainEquiv d n)).trans
    (markedBarCoefficientPack d n F x)

/-- A coefficient with its initial arrow assembles a native label chain. -/
def markedBarNativeChainOfCoefficient (F : MarkedSimplicialPresheafDiagram B) (x : B)
    (b : Fin (n + 1) → B) (a : (markedEvaluatedBarChain F x n b).obj.obj d) :
    MarkedBarNativeChain F x d n := by
  let a' : (x ⟶[SSet.{u}] b 0).obj d × (markedBarChain F n b).obj.obj d := a
  let p := markedBarChainCoefficientEquiv F d n b a'.2
  exact ⟨labelChainOfSuccessors d n b p.1, a'.1, p.2⟩

/-- The assembled native chain encodes exactly its input coefficient. -/
theorem markedBarNativeChainOfCoefficient_decode (F : MarkedSimplicialPresheafDiagram B) (x : B)
    (b : Fin (n + 1) → B) (a : (markedEvaluatedBarChain F x n b).obj.obj d) :
    markedBarNativeChainCoefficientEquiv d n F x (markedBarNativeChainOfCoefficient d n F x b a) = ⟨b, a⟩ := by
  let a' : (x ⟶[SSet.{u}] b 0).obj d × (markedBarChain F n b).obj.obj d := a
  let c := markedBarChainCoefficientEquiv F d n b a'.2
  let k := markedBarLabelChainEquiv d n (labelChainOfSuccessors d n b c.1)
  have h : k = ⟨b, c.1⟩ := (markedBarLabelChainEquiv d n).apply_symm_apply ⟨b, c.1⟩
  have h' : (⟨k, (a'.1, c.2)⟩ :
      Σ k : (Σ b : Fin (n + 1) → B, markedBarConsecutiveArrows d b), markedBarFinalPair d n F x k.1) =
    ⟨⟨b, c.1⟩, (a'.1, c.2)⟩ := Sigma.ext h (by rfl)
  change markedBarCoefficientPack d n F x ⟨k, (a'.1, c.2)⟩ = ⟨b, a⟩
  refine (congrArg (markedBarCoefficientPack d n F x) h').trans ?_
  exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl ((markedBarChainCoefficientEquiv F d n b).symm_apply_apply a'.2)))

/-- Degree restriction acts on a native chain by the original label
simplex operator and on its initial arrow and final value. -/
def MarkedBarNativeChain.restrictDegree {d e : SimplexCategoryᵒᵖ} {n : ℕ}
    {F : MarkedSimplicialPresheafDiagram B} {x : B} (a : MarkedBarNativeChain F x d n) (k : d ⟶ e) :
    MarkedBarNativeChain F x e n :=
  ⟨a.1 ⋙ degreeRestriction B k, (x ⟶[SSet.{u}] a.1.obj 0).map k a.2.1,
    (F.diagram.presheaf.value (a.1.obj (Fin.last n))).map k a.2.2⟩

private theorem labelChainOfSuccessors_restrictDegree {d e : SimplexCategoryᵒᵖ} {n : ℕ}
    (k : d ⟶ e) (b : Fin (n + 1) → B) (a : markedBarConsecutiveArrows d b) :
    labelChainOfSuccessors d n b a ⋙ degreeRestriction B k =
      labelChainOfSuccessors e n b (fun i ↦ (b i.castSucc ⟶[SSet.{u}] b i.succ).map k (a i)) := by
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  let j : Fin n := ⟨i, hi⟩
  change (b j.castSucc ⟶[SSet.{u}] b j.succ).map k
      ((labelChainOfSuccessors d n b a).map (homOfLE (Fin.castSucc_le_succ j))) =
    (labelChainOfSuccessors e n b (fun i ↦ (b i.castSucc ⟶[SSet.{u}] b i.succ).map k (a i))).map
      (homOfLE (Fin.castSucc_le_succ j))
  rw [labelChainOfSuccessors_map, labelChainOfSuccessors_map]

/-- A marked free coefficient is assembled compatibly with every original
vertical operator. -/
theorem markedBarNativeChainOfCoefficient_naturality {d e : SimplexCategoryᵒᵖ} {n : ℕ}
    (F : MarkedSimplicialPresheafDiagram B) (x : B) (k : d ⟶ e) (b : Fin (n + 1) → B)
    (a : (markedEvaluatedBarChain F x n b).obj.obj d) :
    markedBarNativeChainOfCoefficient e n F x b ((markedEvaluatedBarChain F x n b).obj.map k a) =
      (markedBarNativeChainOfCoefficient d n F x b a).restrictDegree k := by
  let a' : (x ⟶[SSet.{u}] b 0).obj d × (markedBarChain F n b).obj.obj d := a
  let c := markedBarChainCoefficientEquiv F d n b a'.2
  let c' := markedBarChainCoefficientEquiv F e n b ((markedBarChain F n b).obj.map k a'.2)
  have h := markedBarChainCoefficientEquiv_naturality F k n b a'.2
  have h₁ : c'.1 = fun i ↦ (b i.castSucc ⟶[SSet.{u}] b i.succ).map k (c.1 i) :=
    congrArg Prod.fst h
  have h₂ : c'.2 = (F.diagram.presheaf.value (b (Fin.last n))).map k c.2 :=
    congrArg Prod.snd h
  have h₃ : labelChainOfSuccessors e n b c'.1 = labelChainOfSuccessors d n b c.1 ⋙ degreeRestriction B k :=
    (congrArg (labelChainOfSuccessors e n b) h₁).trans (labelChainOfSuccessors_restrictDegree k b c.1).symm
  refine Sigma.ext h₃ (heq_of_eq ?_)
  exact Prod.ext rfl h₂

/-- The horizontal evaluation carries exactly the underlying simplices
of the original degreewise free marked bar. -/
def markedBarHorizontalEvaluationFreeEquiv (F : MarkedSimplicialPresheafDiagram B) (x : B) :
    (markedBarHorizontalEvaluation F x (op ⦋n⦌)).obj d ≃ ((markedBarDegree F n).value x).obj.obj d := by
  let E := MarkedSSet.forget.{u} ⋙
    ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
  let : MarkedSSet.forget.{u}.IsLeftAdjoint := MarkedSSet.sharpAdjunction.isLeftAdjoint
  let A := markedEvaluatedBarChain F x n
  let e := (E.mapIso (markedBarDegreeValueIso F x n)).trans
    ((PreservesCoproduct.iso E A).trans (Types.coproductIso fun b ↦ E.obj (A b)))
  exact markedBarEvaluationNativeChainEquiv.trans
    ((markedBarNativeChainCoefficientEquiv d n F x).trans e.symm.toEquiv)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
