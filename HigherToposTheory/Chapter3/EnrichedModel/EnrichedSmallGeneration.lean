module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedIsoColimits
public import HigherToposTheory.Chapter3.EnrichedModel.CardinalSurjectivity
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCocompleteness
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedPerfectness

@[expose] public section

open CategoryTheory Limits ConcreteCategory MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory

universe w u

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

abbrev sourceObjects : EnrArrow (V := V) ⥤ Type w := Arrow.leftFunc ⋙ objects
abbrev targetObjects : EnrArrow (V := V) ⥤ Type w := Arrow.rightFunc ⋙ objects

abbrev mixedPairs : EnrArrow (V := V) ⥤ Type w :=
  testProduct sourceObjects targetObjects

set_option backward.isDefEq.respectTransparency false in
def comparedPair : mixedPairs (V := V) ⟶ targetPairs where
  app f := ↾fun p ↦ (f.hom.obj (show f.left from p.1),p.2)
  naturality a b f := by
    ext p
    let x : a.left := p.1
    exact Prod.ext (congrArg (fun g : a.left ⟶ b.right ↦ g.obj x) (Arrow.w f)) rfl

abbrev witnesses := total (elementTransform (F := Arrow.rightFunc) (comparedPair (V := V)) ⋙ isoWitnesses)

def essSurjTest : witnesses (V := V) ⟶ targetObjects where
  app _ := ↾fun p ↦ p.1.2
  naturality _ _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem essSurjTest_iff (f : EnrArrow (V := V)) :
    Function.Surjective (essSurjTest.app f) ↔ (forgetHo f.hom).EssSurj := by
  constructor
  · intro h
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨⟨⟨a,b⟩, w⟩, (e : b = y)⟩ := h y
    subst b
    exact ⟨a, ⟨localizedIsoEquiv f.right (f.hom.obj a) y w⟩⟩
  · intro h y
    obtain ⟨a, ⟨i⟩⟩ := h.mem_essImage y
    exact ⟨⟨(a,y), (localizedIsoEquiv f.right (f.hom.obj a) y).symm i⟩, rfl⟩

variable [HasColimitsOfSize.{w,w} V] [IsLocallyPresentable.{w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]

omit [IsLocallyPresentable.{w} V] in
set_option backward.isDefEq.respectTransparency false in
theorem witnesses_accessible {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [HasColimitsOfSize.{w,w} (Enr (V := V))]
    [(localizedPoints (𝟙_ V)).IsCardinalAccessible κ] :
    (witnesses (V := V)).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    let R : EnrArrow (V := V) ⥤ Enr (V := V) := Arrow.rightFunc
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
    have hB : IsColimit (mixedPairs.mapCocone c) :=
      isColimit_testProduct (isColimitOfPreserves sourceObjects hc)
        (isColimitOfPreserves targetObjects hc)
    exact isColimit_totalTransform (F := R) comparedPair c isoWitnesses hB
      (fun j p ↦ isoWitnesses_colimit (κ := κ) (isColimitOfPreserves R hc) j
        (comparedPair.app (D.obj j) p))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- An arrow is tested by lifts of the right factor of each original enriched
hom map and by isomorphisms in the actual localized underlying category. -/
theorem enrichedWeakEquivalences_accessible
    (I J : MorphismProperty V) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations V) (hJ : J.rlp = fibrations V)
    (allCofibrant : ∀ X : V, IsCofibrant X) :
    IsAccessibleSubcategory.{w}
      (fun f : EnrArrow (V := V) ↦ enrichedWeakEquivalences V f.hom) := by
  let : IsLocallyPresentable.{w} (Enr (V := V)) := EnrichedCocompleteness.locallyPresentable
  obtain ⟨μ, hμ, _⟩ := IsAccessibleCategory.exists_cardinal.{w} (EnrArrow (V := V))
  obtain ⟨P, hP⟩ := Cylinder.exists_very_good (𝟙_ V)
  let : P.IsVeryGood := hP
  let endpoints (G : MorphismProperty V) (a : G.toSet × Bool) : V :=
    if a.2 then a.1.val.left else a.1.val.right
  let E := ObjectProperty.ofObj (endpoints I) ⊔ ObjectProperty.ofObj (endpoints J) ⊔
    ObjectProperty.ofObj (fun b : Bool ↦ if b then (𝟙_ V) else P.I)
  obtain ⟨ρ, hρ, hE⟩ := ObjectProperty.le_isCardinalPresentable.{w} E
  obtain ⟨κ, hκ, hμκ, hρκ⟩ := Cardinal.SharplyLT.exists_of_pair μ ρ
  let : IsCardinalAccessibleCategory (EnrArrow (V := V)) κ := hμκ.isCardinalAccessibleCategory _
  have hBound (G : MorphismProperty V) (hG : ObjectProperty.ofObj (endpoints G) ≤ E)
      (a : G.toSet) : IsCardinalPresentable a.val.left κ ∧ IsCardinalPresentable a.val.right κ := by
    have hl : IsCardinalPresentable a.val.left ρ := hE _ (hG _ ⟨(a,true)⟩)
    have hr : IsCardinalPresentable a.val.right ρ := hE _ (hG _ ⟨(a,false)⟩)
    exact ⟨isCardinalPresentable_of_le _ hρκ.le, isCardinalPresentable_of_le _ hρκ.le⟩
  have hIb := hBound I (le_trans le_sup_left le_sup_left)
  have hJb := hBound J (le_trans le_sup_right le_sup_left)
  obtain ⟨d, hd⟩ := exists_accessibleModelFactorization J hJ
    (fun a ↦ (hJb a).1) (fun a ↦ (hJb a).2)
  let : d.Z.IsCardinalAccessible κ := hd
  let : (rightFactor d).IsCardinalAccessible κ := rightFactor_accessible d
  let : IsCofibrant (𝟙_ V) := allCofibrant _
  have hC : ObjectProperty.ofObj (fun b : Bool ↦ if b then (𝟙_ V) else P.I) ≤ E :=
    le_sup_right
  let : IsCardinalPresentable (𝟙_ V) ρ := hE _ (hC _ ⟨true⟩)
  let : IsCardinalPresentable P.I ρ := hE _ (hC _ ⟨false⟩)
  let : IsCardinalPresentable (𝟙_ V) κ := isCardinalPresentable_of_le _ hρκ.le
  let : IsCardinalPresentable P.I κ := isCardinalPresentable_of_le _ hρκ.le
  let : (localizedPoints (𝟙_ V)).IsCardinalAccessible κ := localizedPoints_accessible d _ P
  let F : Option (Shrink.{w} I.toSet) → EnrArrow (V := V) ⥤ Type w
    | none => witnesses
    | some a => homTestSource d ((equivShrink I.toSet).symm a).val
  let G : Option (Shrink.{w} I.toSet) → EnrArrow (V := V) ⥤ Type w
    | none => targetObjects
    | some a => homTestTarget d ((equivShrink I.toSet).symm a).val
  let θ : ∀ t, F t ⟶ G t
    | none => essSurjTest
    | some a => homTest d ((equivShrink I.toSet).symm a).val
  let (t : Option (Shrink.{w} I.toSet)) : (F t).IsCardinalAccessible κ := by
    cases t with
    | none => exact witnesses_accessible
    | some a =>
      let b := (equivShrink I.toSet).symm a
      let : IsCardinalPresentable b.val.right κ := (hIb b).2
      let : (lifts b.val).IsCardinalAccessible κ := lifts_accessible b.val
      exact homTotal_accessible (rightFactor d ⋙ lifts b.val)
  let (t : Option (Shrink.{w} I.toSet)) : (G t).IsCardinalAccessible κ := by
    cases t with
    | none =>
      refine ⟨fun K _ _ ↦ ?_⟩
      let : IsFiltered K := isFiltered_of_isCardinalFiltered K κ
      exact comp_preservesColimitsOfShape Arrow.rightFunc objects
    | some a =>
      let b := (equivShrink I.toSet).symm a
      let : IsCardinalPresentable b.val.left κ := (hIb b).1
      let : IsCardinalPresentable b.val.right κ := (hIb b).2
      let : (squares b.val).IsCardinalAccessible κ := squares_accessible b.val
      exact homTotal_accessible (rightFactor d ⋙ squares b.val)
  have e : (fun f : EnrArrow (V := V) ↦ enrichedWeakEquivalences V f.hom) =
      (fun f ↦ ∀ t, Function.Surjective ((θ t).app f)) := by
    funext f
    apply propext
    constructor
    · intro hf t
      cases t with
      | none => exact (essSurjTest_iff f).2 hf.2
      | some a => exact (homTests_iff d I hI f).2 hf.1 _
    · intro hf
      refine ⟨(homTests_iff d I hI f).1 (fun a ↦ ?_), (essSurjTest_iff f).1 (hf none)⟩
      let e : I.toSet ≃ Shrink.{w} I.toSet := equivShrink _
      have h := hf (some (e a))
      change Function.Surjective ((homTest d (e.symm (e a)).val).app f) at h
      exact (e.symm_apply_apply a) ▸ h
  rw [e]
  exact isAccessibleSubcategory_of_cardinalFilteredColimitSurjectivity (μ := κ) F G θ

variable [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]

theorem enrichedWeakEquivalences_perfect
    (I J : MorphismProperty V) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations V) (hJ : J.rlp = fibrations V)
    (allCofibrant : ∀ X : V, IsCofibrant X) :
    IsPerfectMorphismClass.{w} (enrichedWeakEquivalences.{w,w,u} V) :=
  (enrichedPerfectness_iff_accessible allCofibrant).2
    (enrichedWeakEquivalences_accessible I J hI hJ allCofibrant)

end

end HigherToposTheory.EnrichedModel
