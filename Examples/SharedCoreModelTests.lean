module

import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelTests
import Mathlib.CategoryTheory.Presentable.Type

/-! Two lifting tests and their actual Boolean-arrow iterations in a lifted Type category. -/

open CategoryTheory Limits SmallObject
open HigherToposTheory.EnrichedModel HigherToposTheory.PresentableUniverseCore

namespace HigherToposTheory.Examples.SharedCoreModelTests

noncomputable section

private abbrev κ := Cardinal.aleph0.{0}

local instance : Fact κ.IsRegular := Cardinal.fact_isRegular_aleph0
local instance : Fact (Cardinal.lift.{1} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
private abbrev Enlarged := (isContinuous.{0, 1} (Type 0) κ).FullSubcategory

local instance : IsCardinalLocallyPresentable Enlarged (Cardinal.lift.{1} κ) :=
  isCardinalLocallyPresentable_continuousPresheaves.{0, 0} (Type 0) κ

private abbrev J : Type 0 ⥤ Enlarged := toContinuousPresheaves (Type 0) κ
private abbrev hCore := sharedSmallCore.{0, 0} (Type 0) κ

private abbrev attaching (b : Bool) : Bool ⟶ Bool :=
  ↾fun x ↦ if b then x else false

private abbrev generators (b : Bool) : MorphismProperty (Type 0) :=
  MorphismProperty.ofHoms (fun _ : Unit ↦ attaching b)

private abbrev receiver : Bool ⟶ Unit := ↾fun _ ↦ ()

private theorem generators_small (b : Bool) : Small.{0} (generators b).toSet :=
  inferInstance

private theorem generators_left (b : Bool) (a : (generators b).toSet) :
    IsCardinalPresentable a.1.left κ := by
  rcases a with ⟨⟨_, _, _⟩, ⟨_⟩⟩
  exact (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite Bool _ le_rfl)

private theorem generators_right (b : Bool) (a : (generators b).toSet) :
    IsCardinalPresentable a.1.right κ := by
  rcases a with ⟨⟨_, _, _⟩, ⟨_⟩⟩
  exact (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite Bool _ le_rfl)

/-- The two image families distinguish the collapse generator from the identity
generator on an actual noninvertible map in the enlargement. -/
example : (SharedSmallCore.imageGenerators J (generators true)).rlp (J.map receiver) ∧
    ¬ (SharedSmallCore.imageGenerators J (generators false)).rlp (J.map receiver) := by
  rw [SharedSmallCore.imageGenerators_rlp_map_iff hCore.fullyFaithful,
    SharedSmallCore.imageGenerators_rlp_map_iff hCore.fullyFaithful]
  constructor
  · rintro A B f ⟨_⟩
    change HasLiftingProperty (𝟙 Bool) receiver
    infer_instance
  · intro hp
    have hl := hp (attaching false) (MorphismProperty.ofHoms.mk ())
    let sq : CommSq (𝟙 Bool) (attaching false) receiver receiver := ⟨rfl⟩
    obtain ⟨m⟩ := (hl.sq_hasLift sq).exists_lift
    have hl₀ := congrArg (fun f : Bool ⟶ Bool ↦ f false) m.fac_left
    have hl₁ := congrArg (fun f : Bool ⟶ Bool ↦ f true) m.fac_left
    change m.l false = false at hl₀
    change m.l false = true at hl₁
    exact Bool.noConfusion (hl₀.symm.trans hl₁)

/-- Both actual right factors of the same image arrow are presentable at a
single lifted original rank. -/
example :
    letI := cardinalIterationOrderBot (Cardinal.lift.{1} κ)
    ∃ (μ : Cardinal.{0}) (_ : Fact μ.IsRegular),
      letI : Fact (Cardinal.lift.{1} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      (Cardinal.lift.{1} κ).SharplyLT (Cardinal.lift.{1} μ) ∧
      ∀ b, letI := hCore.imageGenerators_isCardinalForSmallObjectArgument κ le_rfl
            (generators b) (generators_small b) (generators_left b)
          IsCardinalPresentable
            (Arrow.mk (πObj (SharedSmallCore.imageGenerators J (generators b))
              (Cardinal.lift.{1} κ) (J.map receiver))) (Cardinal.lift.{1} μ) := by
  let := cardinalIterationOrderBot (Cardinal.lift.{1} κ)
  obtain ⟨μ, hμ, hsharp, hpres⟩ :=
    hCore.exists_commonLiftedSmallObjectIterationRank κ le_rfl
      generators generators_small generators_left generators_right
  have : Fact (Cardinal.lift.{1} μ).IsRegular := ⟨Cardinal.IsRegular.lift hμ.out⟩
  have : IsCardinalLocallyPresentable Enlarged (Cardinal.lift.{1} μ) :=
    IsCardinalLocallyPresentable.of_le _ hsharp.le
  have hκμ : κ ≤ μ := Cardinal.lift_le.1 hsharp.le
  have : IsCardinalPresentable Bool μ :=
    (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite Bool _ hκμ)
  have : IsCardinalPresentable Unit μ :=
    (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite Unit _ hκμ)
  have := hCore.isCardinalPresentable_obj μ hκμ Bool
  have := hCore.isCardinalPresentable_obj μ hκμ Unit
  have hp : IsCardinalPresentable (Arrow.mk (J.map receiver)) (Cardinal.lift.{1} μ) :=
    Comma.isCardinalPresentable_mk (F₁ := 𝟭 Enlarged) (F₂ := 𝟭 Enlarged) _
  refine ⟨μ, hμ, hsharp, fun b ↦ ?_⟩
  let := hCore.imageGenerators_isCardinalForSmallObjectArgument κ le_rfl
    (generators b) (generators_small b) (generators_left b)
  let G' := SharedSmallCore.imageGenerators J (generators b)
  let p := Arrow.mk (J.map receiver)
  let κ' := Cardinal.lift.{1} κ
  let T := iteration G' κ'
  have : IsCardinalPresentable (T.obj (Arrow.mk (J.map receiver))) (Cardinal.lift.{1} μ) :=
    (hpres b).le_inverseImage_isCardinalPresentable _ hp
  let e : Arrow.mk (πObj G' κ' p.hom) ≅ T.obj p :=
    Arrow.isoMk (Iso.refl _) (iterationObjRightIso G' κ' p) (by
      change 𝟙 _ ≫ (T.obj p).hom = πObj G' κ' p.hom ≫ ((ιIteration G' κ').app p).right
      rw [Category.id_comp]
      exact (πObj_ιIteration_app_right G' κ' (J.map receiver)).symm)
  exact isCardinalPresentable_of_iso e.symm _

end

end HigherToposTheory.Examples.SharedCoreModelTests
