module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarCotensorEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafPresentability
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private theorem isIso_of_postcomposition_bijective {C : Type*} [Category* C] {X Y : C} (f : X ⟶ Y)
    (h : ∀ U : C, Function.Bijective (fun t : U ⟶ X ↦ t ≫ f)) : IsIso f := by
  obtain ⟨g, hgf⟩ := (h Y).2 (𝟙 Y)
  change g ≫ f = 𝟙 Y at hgf
  have hfg : f ≫ g = 𝟙 X := (h X).1 (by
    change (f ≫ g) ≫ f = 𝟙 X ≫ f
    rw [Category.assoc, hgf, Category.comp_id, Category.id_comp])
  exact ⟨⟨g, hfg, hgf⟩⟩

private theorem scalarExtensionHomEquiv_conjugate {C E : Type*} [Category* C] [Category* E]
    {L₀ L₁ : C ⥤ E} {R₀ R₁ : E ⥤ C} (a₀ : L₀ ⊣ R₀) (a₁ : L₁ ⊣ R₁)
    (t : L₀ ⟶ L₁) {X : C} {Y : E} (f : L₁.obj X ⟶ Y) :
    a₀.homEquiv X Y (t.app X ≫ f) =
      a₁.homEquiv X Y f ≫ (conjugateEquiv a₁ a₀ t).app Y := by
  let ρ := conjugateEquiv a₁ a₀ t
  have hU : a₁.unit.app X ≫ ρ.app (L₁.obj X) = a₀.unit.app X ≫ R₀.map (t.app X) :=
    unit_conjugateEquiv a₁ a₀ t X
  have hF : R₁.map f ≫ ρ.app Y = ρ.app (L₁.obj X) ≫ R₀.map f := ρ.naturality f
  change a₀.homEquiv X Y (t.app X ≫ f) = a₁.homEquiv X Y f ≫ ρ.app Y
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, R₀.map_comp, Category.assoc, hF,
    ← Category.assoc (a₁.unit.app X), hU, Category.assoc]

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (W : MarkedSSet.{u})

private def scalarExtendAdjunction₀ :
    markedScalarFunctor W ⋙ extend i ⊣ restrict i ⋙ markedScalarCotensorFunctor W :=
  (markedScalarCotensorAdjunction W).comp (extendAdjunction i)

private def scalarExtendAdjunction₁ :
    extend i ⋙ markedScalarFunctor W ⊣ markedScalarCotensorFunctor W ⋙ restrict i :=
  (extendAdjunction i).comp (markedScalarCotensorAdjunction W)

private def markedScalarCotensorRestriction :
    markedScalarCotensorFunctor W ⋙ restrict i ⟶ restrict i ⋙ markedScalarCotensorFunctor W :=
  conjugateEquiv (scalarExtendAdjunction₁ i W) (scalarExtendAdjunction₀ i W) (markedScalarExtend i W)

private theorem isIso_markedScalarCotensorRestriction_component (G : MarkedSimplicialPresheafDiagram D)
    (x : B) : IsIso (component ((markedScalarCotensorRestriction i W).app G) x) := by
  let A := scalarExtendAdjunction₀ i W
  let B' := scalarExtendAdjunction₁ i W
  let e := freeMarkedEvaluationAdjunction x
  let E := evaluate x
  let t := markedScalarExtend i W
  let ρ := markedScalarCotensorRestriction i W
  let R₀ := restrict i ⋙ markedScalarCotensorFunctor W
  let R₁ := markedScalarCotensorFunctor W ⋙ restrict i
  change IsIso (E.map (ρ.app G))
  apply isIso_of_postcomposition_bijective
  intro M
  let U := (freeMarkedEvaluation x).obj M
  let φ₀ := e.homEquiv M (R₀.obj G)
  let φ₁ := e.homEquiv M (R₁.obj G)
  let : IsIso (t.app U) := isIso_markedScalarExtend_free i W x M
  let Q := (e.homEquiv M (R₁.obj G)).symm.trans ((B'.homEquiv U G).symm.trans
    (((asIso (t.app U)).symm.homCongr (Iso.refl G)).trans ((A.homEquiv U G).trans φ₀)))
  have hQ (f : M ⟶ E.obj (R₁.obj G)) : Q f = f ≫ E.map (ρ.app G) := by
    let g := (B'.homEquiv U G).symm (φ₁.symm f)
    change φ₀ (A.homEquiv U G (t.app U ≫ g ≫ 𝟙 G)) = _
    rw [Category.comp_id]
    have h₀ : A.homEquiv U G (t.app U ≫ g) = B'.homEquiv U G g ≫ ρ.app G :=
      scalarExtensionHomEquiv_conjugate A B' t g
    have h₁ : B'.homEquiv U G g = φ₁.symm f := Equiv.apply_symm_apply _ _
    rw [h₀, h₁]
    exact (e.homEquiv_naturality_right (φ₁.symm f) (ρ.app G)).trans
      (congrArg (· ≫ E.map (ρ.app G)) (φ₁.apply_symm_apply f))
  exact (funext hQ) ▸ Q.bijective

/-- The original marked scalar extension mate is an isomorphism on
every original marked diagram. -/
theorem isIso_markedScalarExtend :
    IsIso (markedScalarExtend i W) := by
  let t := markedScalarExtend i W
  let ρ := markedScalarCotensorRestriction i W
  have hρ (G : MarkedSimplicialPresheafDiagram D) : IsIso (ρ.app G) :=
    isIso_of_markedComponents (ρ.app G) (isIso_markedScalarCotensorRestriction_component i W G)
  let : ∀ G, IsIso (ρ.app G) := hρ
  let : IsIso ρ := NatIso.isIso_of_isIso_app ρ
  let e := (conjugateIsoEquiv (scalarExtendAdjunction₁ i W) (scalarExtendAdjunction₀ i W)).symm (asIso ρ)
  have he : e.hom = t := Equiv.symm_apply_apply _ _
  change IsIso t
  rw [← he]
  infer_instance

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
