module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter5.UndercategoryHomotopyPullbacks
import HigherToposTheory.Chapter2.UndercategoryLeftFibration

/-!
# Colimits in Joyal homotopy pullbacks

[HTT Lemma 5.4.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=454)
(April 9, 2017, printed pp. 436–437). Apply Lemma 5.4.5.2 to the square of
undercategories furnished by Lemma 5.4.5.4. The vertex equivalence identifies
the induced maps on the undercategories with postcomposition of the actual
right cones, retaining their restrictions to the given diagram shape.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

set_option autoImplicit false

universe u

namespace HigherToposTheory

private theorem exists_colimitDiagram_iff_exists_initial {K X : SSet.{u}} (f : K ⟶ X) :
    (∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c) ↔
    ∃ v : (simplicialUndercategory f) _⦋0⦌, IsInitial (simplicialUndercategory f) v := by
  constructor
  · rintro ⟨c, hc, hcol⟩
    let v := (simplicialUndercategoryVertexEquiv f).symm ⟨c, hc⟩
    refine ⟨v, ?_⟩
    change IsInfinityColimit f v
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hcol
  · rintro ⟨v, hv⟩
    exact ⟨(simplicialUndercategoryVertexEquiv f v).val,
      (simplicialUndercategoryVertexEquiv f v).property,
      (isInfinityColimit_iff_isColimitDiagram f v).1 hv⟩

private theorem preservesInitialObjects_simplicialUndercategoryPostcompTo
    {K X Y : SSet.{u}} (f : K ⟶ X) {g : K ⟶ Y} (p : X ⟶ Y) (h : f ≫ p = g)
    (hp : ∀ c : simplicialRightCone K ⟶ X, IsColimitDiagram c → IsColimitDiagram (c ≫ p)) :
    PreservesInitialObjects (simplicialUndercategoryPostcompTo f p h) := by
  subst g
  intro v hv
  change IsInfinityColimit (f ≫ p) ((simplicialUndercategoryPostcomp f p).app (op ⦋0⦌) v)
  rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
  exact hp _ ((isInfinityColimit_iff_isColimitDiagram f v).1 hv)

/-- **HTT Lemma 5.4.5.5.** Suppose the two sides of the given Joyal homotopy
Cartesian square admit `K`-indexed colimits and the two maps to the base preserve
them. A right cone on the original diagram `f` is a colimit exactly when both
of its original projections are colimits. There exists a colimit cone whose
restriction to `K` is `f`. -/
theorem IsJoyalHomotopyCartesian.colimitDiagrams
    {K P X B Y : SSet.{u}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory]
    [Y.Quasicategory] {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (h : IsJoyalHomotopyCartesian a b p q)
    (hX : ∀ f : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c)
    (hB : ∀ f : K ⟶ B, ∃ c : simplicialRightCone K ⟶ B,
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c)
    (hp : ∀ c : simplicialRightCone K ⟶ X, IsColimitDiagram c → IsColimitDiagram (c ≫ p))
    (hq : ∀ c : simplicialRightCone K ⟶ B, IsColimitDiagram c → IsColimitDiagram (c ≫ q))
    (f : K ⟶ P) :
    (∀ c : simplicialRightCone K ⟶ P, simplicialRightConeDiagram.app K ≫ c = f →
      (IsColimitDiagram c ↔ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b))) ∧
    ∃ c : simplicialRightCone K ⟶ P,
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c := by
  let : (simplicialUndercategory f).Quasicategory := quasicategory_simplicialUndercategory f
  let : (simplicialUndercategory (f ≫ a)).Quasicategory :=
    quasicategory_simplicialUndercategory (f ≫ a)
  let : (simplicialUndercategory (f ≫ b)).Quasicategory :=
    quasicategory_simplicialUndercategory (f ≫ b)
  let : (simplicialUndercategory ((f ≫ b) ≫ q)).Quasicategory :=
    quasicategory_simplicialUndercategory ((f ≫ b) ≫ q)
  obtain ⟨detect, existsInitial⟩ := (isJoyalHomotopyCartesian_simplicialUndercategory h f).initialObjects
    ((exists_colimitDiagram_iff_exists_initial (f ≫ a)).1 (hX (f ≫ a)))
    ((exists_colimitDiagram_iff_exists_initial (f ≫ b)).1 (hB (f ≫ b)))
    (preservesInitialObjects_simplicialUndercategoryPostcompTo (f ≫ a) p
      (by rw [Category.assoc, h.w, ← Category.assoc]) hp)
    (preservesInitialObjects_simplicialUndercategoryPostcompTo _ q rfl hq)
  refine ⟨?_, (exists_colimitDiagram_iff_exists_initial f).2 existsInitial⟩
  intro c hc
  let v := (simplicialUndercategoryVertexEquiv f).symm ⟨c, hc⟩
  have hv : (simplicialUndercategoryVertexEquiv f v).val = c := by
    dsimp only [v]
    rw [Equiv.apply_symm_apply]
  have hvDetect := detect v
  change IsInfinityColimit f v ↔
    IsInfinityColimit (f ≫ a) ((simplicialUndercategoryPostcomp f a).app (op ⦋0⦌) v) ∧
    IsInfinityColimit (f ≫ b) ((simplicialUndercategoryPostcomp f b).app (op ⦋0⦌) v) at hvDetect
  simpa only [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp,
    hv] using hvDetect

end HigherToposTheory
