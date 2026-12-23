module

public import HigherToposTheory.Chapter3.MarkedDiagramHomCellLifting
public import HigherToposTheory.Chapter3.SharpRightAnodyne

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev SharpMapObj (X Y : MarkedSSet.{u}) : SSet.{u} := X.sharpMap Y

private abbrev post (X : MarkedSSet.{u}) {Y Z : MarkedSSet.{u}} (p : Y ⟶ Z) : SharpMapObj X Y ⟶ SharpMapObj X Z :=
  markedCoreFunctor.map ((ihom X).map p)

private abbrev precomp {X Y : MarkedSSet.{u}} (p : X ⟶ Y) (Z : MarkedSSet.{u}) : SharpMapObj Y Z ⟶ SharpMapObj X Z :=
  markedCoreFunctor.map ((pre p).app Z)

/-- Sharp mapping simplices are actual marked families parametrized by maximal markings. -/
abbrev sharpFamily (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    (K ⟶ (X.sharpMap Y : SSet.{u})) ≃ (sharp.obj K ⊗ X ⟶ Y) :=
  ((sharpCoreAdjunction.homEquiv _ _).symm.trans ((ihom.adjunction X).homEquiv _ _).symm).trans
    ((β_ (sharp.obj K) X).symm.homCongr (Iso.refl _))

private theorem sharpFamily_apply {K : SSet.{u}} {X Y : MarkedSSet.{u}} (a : K ⟶ SharpMapObj X Y) :
    sharpFamily K X Y a = (β_ (sharp.obj K) X).hom ≫
      uncurry ((sharpCoreAdjunction.homEquiv _ _).symm a) := by
  change ((β_ (sharp.obj K) X).hom ≫ uncurry ((sharpCoreAdjunction.homEquiv _ _).symm a)) ≫ 𝟙 Y = _
  exact Category.comp_id _

private theorem sharpFamily_parameter {K L : SSet.{u}} {X Y : MarkedSSet.{u}}
    (f : K ⟶ L) (a : L ⟶ SharpMapObj X Y) :
    sharpFamily K X Y (f ≫ a) = sharp.map f ▷ X ≫ sharpFamily L X Y a := by
  rw [sharpFamily_apply, sharpFamily_apply, sharpCoreAdjunction.homEquiv_naturality_left_symm,
    uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

private theorem sharpFamily_post {K : SSet.{u}} {X Y Z : MarkedSSet.{u}} (p : Y ⟶ Z) (a : K ⟶ SharpMapObj X Y) :
    sharpFamily K X Z (a ≫ post X p) = sharpFamily K X Y a ≫ p := by
  rw [sharpFamily_apply, sharpFamily_apply]
  change _ ≫ uncurry ((sharpCoreAdjunction.homEquiv _ _).symm
    (a ≫ markedCoreFunctor.map ((ihom X).map p))) = _
  rw [sharpCoreAdjunction.homEquiv_naturality_right_symm, uncurry_natural_right, Category.assoc]
  rfl

private theorem sharpFamily_pre {K : SSet.{u}} {X Y Z : MarkedSSet.{u}} (p : X ⟶ Y) (a : K ⟶ SharpMapObj Y Z) :
    sharpFamily K X Z (a ≫ precomp p Z) = sharp.obj K ◁ p ≫ sharpFamily K Y Z a := by
  rw [sharpFamily_apply, sharpFamily_apply]
  change _ ≫ uncurry ((sharpCoreAdjunction.homEquiv _ _).symm
    (a ≫ markedCoreFunctor.map ((pre p).app Z))) = _
  rw [sharpCoreAdjunction.homEquiv_naturality_right_symm, uncurry_pre_app,
    BraidedCategory.braiding_naturality_right_assoc]
  rfl

/-- Postcomposition by a marked trivial fibration lifts against every
monomorphism of simplicial parameters on the actual sharp mapping objects. -/
theorem rlp_sharpMapPostcomposition (U : MarkedSSet.{u}) {W Z : MarkedSSet.{u}} (p : W ⟶ Z)
    (hp : MarkedSSet.cofibrations.rlp p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (markedCoreFunctor.map ((ihom U).map p)) := by
  intro K L j hj
  let : Mono j := hj
  refine ⟨fun {a b} s ↦ ?_⟩
  let a₀ := sharpFamily K U W a
  let b₀ := sharpFamily L U Z b
  have hw : a₀ ≫ p = (sharp.map j ▷ U) ≫ (sharp.obj L ◁ 𝟙 U) ≫ b₀ := by
    have h := congrArg (sharpFamily K U Z) s.w
    rw [sharpFamily_post, sharpFamily_parameter] at h
    simpa only [whiskerLeft_id, Category.id_comp] using h
  obtain ⟨l₀, hl₁, hl₂⟩ :=
    MarkedSimplicialPresheafDiagram.exists_lift_markedHomCell j (𝟙 U) p hp a₀ b₀ hw
  let l := (sharpFamily L U W).symm l₀
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply (sharpFamily K U W).injective
    rw [sharpFamily_parameter]
    change _ ≫ (sharpFamily L U W) ((sharpFamily L U W).symm l₀) = a₀
    rw [Equiv.apply_symm_apply]
    exact hl₁
  · apply (sharpFamily L U Z).injective
    rw [sharpFamily_post]
    change (sharpFamily L U W) ((sharpFamily L U W).symm l₀) ≫ p = b₀
    rw [Equiv.apply_symm_apply]
    simpa only [whiskerLeft_id, Category.id_comp] using hl₂

/-- The simplicial set of commutative squares between two actual marked
maps, parametrized by a sharply marked simplicial set. -/
def sharpMarkedArrowHom {U V W Z : MarkedSSet.{u}} (q : U ⟶ V) (p : W ⟶ Z) : SSet.{u} :=
  pullback (post U p) (precomp q Z)

/-- The projection of the sharp SharpMapObj of arrows to maps on the codomains. -/
def sharpMarkedArrowHomCodomain {U V W Z : MarkedSSet.{u}} (q : U ⟶ V) (p : W ⟶ Z) :
    sharpMarkedArrowHom q p ⟶ (V.sharpMap Z : SSet.{u}) :=
  pullback.snd (post U p) (precomp q Z)

/-- An actual marked trivial fibration makes the codomain projection on
sharp Homs of arrows a trivial Kan fibration in its genuine lifting class. -/
theorem rlp_sharpMarkedArrowHomCodomain {U V W Z : MarkedSSet.{u}} (q : U ⟶ V) (p : W ⟶ Z)
    (hp : MarkedSSet.cofibrations.rlp p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sharpMarkedArrowHomCodomain q p) := by
  intro K L j hj
  refine ⟨fun {a b} s ↦ ?_⟩
  let : Mono j := hj
  let k := pullback.fst (post U p) (precomp q Z)
  let r := pullback.snd (post U p) (precomp q Z)
  let a₀ := sharpFamily K U W (a ≫ k)
  let b₀ := sharpFamily L V Z b
  have h : (a ≫ k) ≫ post U p = (j ≫ b) ≫ precomp q Z := by
    rw [Category.assoc, show k ≫ post U p = r ≫ precomp q Z from pullback.condition,
      ← Category.assoc, show a ≫ r = j ≫ b from s.w]
  have h₀ : a₀ ≫ p = (sharp.map j ▷ U) ≫ (sharp.obj L ◁ q) ≫ b₀ := by
    have h₁ := congrArg (sharpFamily K U Z) h
    rw [sharpFamily_post, sharpFamily_parameter, sharpFamily_pre] at h₁
    exact h₁
  obtain ⟨l₀, h₁, h₂⟩ := MarkedSimplicialPresheafDiagram.exists_lift_markedHomCell j q p hp a₀ b₀ h₀
  let l := (sharpFamily L U W).symm l₀
  have hl : l ≫ post U p = b ≫ precomp q Z := by
    apply (sharpFamily L U Z).injective
    rw [sharpFamily_post, sharpFamily_pre]
    change (sharpFamily L U W) ((sharpFamily L U W).symm l₀) ≫ p = _
    rw [Equiv.apply_symm_apply]
    exact h₂
  have hl' : j ≫ l = a ≫ k := by
    apply (sharpFamily K U W).injective
    rw [sharpFamily_parameter]
    change _ ≫ (sharpFamily L U W) ((sharpFamily L U W).symm l₀) = a₀
    rw [Equiv.apply_symm_apply]
    exact h₁
  refine ⟨⟨pullback.lift l b hl, ?_, pullback.lift_snd _ _ _⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    exact hl'
  · rw [Category.assoc, pullback.lift_snd]
    exact s.w.symm

end

end HigherToposTheory.MarkedSSet
