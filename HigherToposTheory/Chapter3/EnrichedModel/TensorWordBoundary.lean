module

public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import HigherToposTheory.Chapter1.CofibrantPushoutWeakEquivalence

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory

namespace HigherToposTheory.EnrichedModel

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasInitial V] [HasPushouts V]

/-- Restrict the pushout-product axiom to an initial map in the first variable. -/
theorem whiskerLeft_mem_of_pushoutProduct (P : MorphismProperty V) [P.RespectsIso]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    {X Y : V} (A : V) (f : X ⟶ Y)
    (h : P (Arrow.mk (initial.to A) □ Arrow.mk f).hom) : P (A ◁ f) := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor V) (initial.to A) f
  have hX : IsInitial ((⊥_ V) ⊗ X) := initialIsInitial.isInitialObj (tensorRight X) _
  have hY : IsInitial ((⊥_ V) ⊗ Y) := initialIsInitial.isInitialObj (tensorRight Y) _
  have hIso : IsIso ((⊥_ V) ◁ f) := isIso_of_isInitial hX hY _
  have : IsIso sq.inl := sq.isPushout.isIso_inl_of_isIso
    (show IsIso (((curriedTensor V).obj (⊥_ V)).map f) from hIso)
  have hcomp : P (sq.inl ≫ sq.ι) := MorphismProperty.RespectsIso.precomp _ _ _ h
  change P (((curriedTensor V).obj A).map f)
  exact sq.inl_ι ▸ hcomp

/-- Restrict the pushout-product axiom to an initial map in the second variable. -/
theorem whiskerRight_mem_of_pushoutProduct (P : MorphismProperty V) [P.RespectsIso]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    {X Y : V} (A : V) (f : X ⟶ Y)
    (h : P (Arrow.mk f □ Arrow.mk (initial.to A)).hom) : P (f ▷ A) := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor V) f (initial.to A)
  have hX : IsInitial (X ⊗ (⊥_ V)) := initialIsInitial.isInitialObj (tensorLeft X) _
  have hY : IsInitial (Y ⊗ (⊥_ V)) := initialIsInitial.isInitialObj (tensorLeft Y) _
  have hIso : IsIso (f ▷ (⊥_ V)) := isIso_of_isInitial hX hY _
  have : IsIso sq.inr := sq.isPushout.isIso_inr_of_isIso
    (show IsIso (((curriedTensor V).map f).app (⊥_ V)) from hIso)
  have hcomp : P (sq.inr ≫ sq.ι) := MorphismProperty.RespectsIso.precomp _ _ _ h
  change P (((curriedTensor V).map f).app A)
  exact sq.inr_ι ▸ hcomp

/-- Append an old hom to a word-boundary arrow. -/
noncomputable def appendHom (P : Arrow V) (A : V) : Arrow V :=
  Arrow.mk (P.hom ▷ A)

/-- The iterated punctured tensor cube. Its right endpoint is the full tensor word.
At length zero the boundary is initial. At a successor the boundary allows a restricted
letter in the prefix or in the last slot. The appended old hom is never restricted. -/
noncomputable def wordBoundary {S T : V} (i : S ⟶ T) (A : ℕ → V) : ℕ → Arrow V
  | 0 => Arrow.mk (initial.to (A 0))
  | n + 1 => appendHom (wordBoundary i A n □ Arrow.mk i) (A (n + 1))

def tensorWord (A : ℕ → V) (T : V) : ℕ → V
  | 0 => A 0
  | n + 1 => (tensorWord A T n ⊗ T) ⊗ A (n + 1)

theorem wordBoundary_right {S T : V} (i : S ⟶ T) (A : ℕ → V) (n : ℕ) :
    (wordBoundary i A n).right = tensorWord A T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((wordBoundary i A n).right ⊗ T) ⊗ A (n + 1) = _
    rw [ih]
    rfl

/-- The actual comparison on both legs of the last, unrestricted tensor factor. -/
noncomputable def appendHomMap {P Q : Arrow V} (a : P ⟶ Q) {A B : V} (f : A ⟶ B) :
    appendHom P A ⟶ appendHom Q B :=
  Arrow.homMk (a.left ⊗ₘ f) (a.right ⊗ₘ f) (by
    change (a.left ⊗ₘ f) ≫ (Q.hom ▷ B) = (P.hom ▷ A) ≫ (a.right ⊗ₘ f)
    rw [← tensorHom_id, ← tensorHom_id]
    simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Arrow.w a])

/-- Map the punctured tensor cube, retaining the actual maps of all old hom factors. -/
noncomputable def wordBoundaryMap {S T : V} (i : S ⟶ T) {A B : ℕ → V}
    (f : ∀ n, A n ⟶ B n) : ∀ n, wordBoundary i A n ⟶ wordBoundary i B n
  | 0 => Arrow.homMk (𝟙 _) (f 0) (initialIsInitial.hom_ext _ _)
  | n + 1 => appendHomMap ((Arrow.pushoutProduct.map (wordBoundaryMap i f n)).app (Arrow.mk i))
      (f (n + 1))

theorem wordBoundary_cofibration [ModelCategory V]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    (allCofibrant : ∀ X : V, IsCofibrant X)
    (pushoutProductCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    {S T : V} (i : S ⟶ T) [Cofibration i] (A : ℕ → V) (n : ℕ) :
    Cofibration (wordBoundary i A n).hom := by
  induction n with
  | zero => exact allCofibrant (A 0)
  | succ n ih =>
    let P := wordBoundary i A n □ Arrow.mk i
    have hP : Cofibration P.hom := pushoutProductCof _ _ ih (show Cofibration i from inferInstance)
    change Cofibration (P.hom ▷ A (n + 1))
    apply (cofibration_iff _).mpr
    apply whiskerRight_mem_of_pushoutProduct (cofibrations V)
    exact (cofibration_iff _).mp (pushoutProductCof (Arrow.mk P.hom)
      (Arrow.mk (initial.to (A (n + 1)))) hP (allCofibrant _))

/-- The full tensor-word comparison is a weak equivalence on the original map. -/
theorem wordBoundaryMap_right_weakEquivalence [ModelCategory V]
    [(weakEquivalences V).IsMonoidal]
    {S T : V} (i : S ⟶ T) {A B : ℕ → V} (f : ∀ n, A n ⟶ B n)
    (hf : ∀ n, WeakEquivalence (f n)) (n : ℕ) :
    WeakEquivalence (wordBoundaryMap i f n).right := by
  induction n with
  | zero => exact hf 0
  | succ n ih =>
    change WeakEquivalence (((wordBoundaryMap i f n).right ▷ T) ⊗ₘ f (n + 1))
    rw [weakEquivalence_iff] at ih ⊢
    exact (weakEquivalences V).tensorHom_mem _ _
      ((weakEquivalences V).whiskerRight_mem _ ih _)
      ((weakEquivalence_iff _).mp (hf _))

end HigherToposTheory.EnrichedModel
