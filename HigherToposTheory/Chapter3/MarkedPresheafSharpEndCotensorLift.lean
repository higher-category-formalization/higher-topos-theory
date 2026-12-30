module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarCotensorEvaluation
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCotensorEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCotensorAdjunction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension

public section

open CategoryTheory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {B : SmallSimplicialCategory.{u}}

local notation "D" => MarkedSimplicialPresheafDiagram B

private theorem markedScalarCotensor_homEquiv_parameter {W W' : MarkedSSet.{u}} (p : W ⟶ W')
    {F Z : D} (g : (markedScalarFunctor W').obj F ⟶ Z) :
    (markedScalarCotensorAdjunction W).homEquiv F Z ((markedScalarParameter p).app F ≫ g) =
      (markedScalarCotensorAdjunction W').homEquiv F Z g ≫ (markedScalarCotensorParameter p).app Z := by
  let a := markedScalarCotensorAdjunction W (B := B)
  let e := markedScalarCotensorAdjunction W' (B := B)
  let τ := markedScalarParameter (B := B) p
  let ρ := markedScalarCotensorParameter (B := B) p
  let R := markedScalarCotensorFunctor (B := B) W
  let R' := markedScalarCotensorFunctor (B := B) W'
  change a.homEquiv F Z (τ.app F ≫ g) = e.homEquiv F Z g ≫ ρ.app Z
  have hu : e.unit.app F ≫ ρ.app ((markedScalarFunctor W').obj F) =
      a.unit.app F ≫ R.map (τ.app F) :=
    unit_conjugateEquiv e a τ F
  have hg : R'.map g ≫ ρ.app Z = ρ.app ((markedScalarFunctor W').obj F) ≫ R.map g :=
    ρ.naturality g
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, R.map_comp, Category.assoc, hg,
    ← Category.assoc (e.unit.app F), hu, Category.assoc]

/-- A lifting problem for a sharply parametrized original diagram map
is the same lifting problem against restriction of the marked cotensor. -/
theorem hasLiftingProperty_markedSharpEndPrecomp_of_cotensor
    {K L : SSet.{u}} (j : K ⟶ L) {F F' : D} (i : F ⟶ F') (Z : D)
    (hi : HasLiftingProperty i ((markedScalarCotensorParameter (sharp.map j)).app Z)) :
    HasLiftingProperty j (markedSharpEndPrecomp i Z) := by
  let σ := sharp.map j
  let K' := sharp.obj K
  let L' := sharp.obj L
  let aK := markedScalarCotensorAdjunction K' (B := B)
  let aL := markedScalarCotensorAdjunction L' (B := B)
  let ρ := (markedScalarCotensorParameter σ).app Z
  refine ⟨fun {a b} s ↦ ?_⟩
  let a₀ := markedSharpEndFamilies F' Z K a
  let b₀ := markedSharpEndFamilies F Z L b
  let a₁ := aK.homEquiv F' Z a₀
  let b₁ := aL.homEquiv F Z b₀
  have h₀ : (markedScalarFunctor K').map i ≫ a₀ =
      (markedScalarParameter σ).app F ≫ b₀ :=
    (markedSharpEndFamilies_precomp i Z a).symm.trans
      ((congrArg (markedSharpEndFamilies F Z K) s.w).trans (markedSharpEndFamilies_parameter F Z j b))
  have h₁ : i ≫ a₁ = b₁ ≫ ρ := by
    exact (aK.homEquiv_naturality_left i a₀).symm.trans
      ((congrArg (aK.homEquiv F Z) h₀).trans (markedScalarCotensor_homEquiv_parameter σ b₀))
  let sq : CommSq b₁ i ρ a₁ := ⟨h₁.symm⟩
  obtain ⟨t⟩ := (hi.sq_hasLift sq).exists_lift
  let m := (aL.homEquiv F' Z).symm t.l
  let l := (markedSharpEndFamilies F' Z L).symm m
  have hM : markedSharpEndFamilies F' Z L l = m := Equiv.apply_symm_apply _ _
  have hT : aL.homEquiv F' Z m = t.l := Equiv.apply_symm_apply _ _
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply (markedSharpEndFamilies F' Z K).injective
    rw [markedSharpEndFamilies_parameter, hM]
    apply (aK.homEquiv F' Z).injective
    change aK.homEquiv F' Z ((markedScalarParameter σ).app F' ≫ m) = a₁
    exact (markedScalarCotensor_homEquiv_parameter σ m).trans
      ((congrArg (· ≫ ρ) hT).trans t.fac_right)
  · apply (markedSharpEndFamilies F Z L).injective
    rw [markedSharpEndFamilies_precomp, hM]
    apply (aL.homEquiv F Z).injective
    change aL.homEquiv F Z ((markedScalarFunctor L').map i ≫ m) = b₁
    exact (aL.homEquiv_naturality_left i m).trans ((congrArg (i ≫ ·) hT).trans t.fac_left)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
