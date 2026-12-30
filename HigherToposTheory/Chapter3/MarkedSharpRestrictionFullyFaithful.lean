module

public import HigherToposTheory.Chapter3.MarkedPresheafStrictSharpRestriction
public import HigherToposTheory.Chapter3.MarkedRestrictionObjectComposition
public import HigherToposTheory.Chapter3.MarkedRefinedComponentCoherence
import all HigherToposTheory.Chapter3.MarkedRefinedComponentCoherence
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory Limits SSet Opposite

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local notation "Dg" => MarkedSimplicialPresheafDiagram

/-- The exact identity restriction acts by the identity on the
original marked diagram category. -/
def markedRestrictIdentityIso (B : SmallSimplicialCategory.{u}) : restrict (𝟙 B) ≅ 𝟭 (Dg B) :=
  NatIso.ofComponents (fun F ↦ eqToIso (restrict_obj_id_eq F)) (fun {F G} f ↦ by
    apply marked_component_ext
    intro b
    let V := evaluate b
    have hF : component (eqToHom (restrict_obj_id_eq F)) b = 𝟙 (F.value b) := by
      have h := component_eqToHom (restrict_obj_id_eq F) b
      exact h.trans (eqToHom_refl _ _)
    have hG : component (eqToHom (restrict_obj_id_eq G)) b = 𝟙 (G.value b) := by
      have h := component_eqToHom (restrict_obj_id_eq G) b
      exact h.trans (eqToHom_refl _ _)
    change V.map ((restrict (𝟙 B)).map f ≫ eqToHom (restrict_obj_id_eq G)) =
      V.map (eqToHom (restrict_obj_id_eq F) ≫ f)
    rw [V.map_comp, V.map_comp]
    change component ((restrict (𝟙 B)).map f) b ≫ component (eqToHom (restrict_obj_id_eq G)) b =
      component (eqToHom (restrict_obj_id_eq F)) b ≫ component f b
    rw [hG, hF, markedRestrict_component]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

open MarkedSSet in
/-- If the original restriction is fully faithful, the induced map on
the actual marked sharp mapping spaces is an isomorphism. -/
theorem markedSharpRestriction_isIso_of_fullyFaithful {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) (F G : Dg D) (h : (restrict i).FullyFaithful) :
    IsIso (markedSharpDiagramEndRestriction i F G) := by
  let R := restrict i
  let r := markedSharpDiagramEndRestriction i F G
  have hk (K : SSet.{u}) : Function.Bijective (fun f : K ⟶ markedSharpDiagramEnd F G ↦ f ≫ r) := by
    let e := markedScalarRestrictIso i (MarkedSSet.sharp.obj K) F
    let a := markedSharpEndFamilies F G K
    let b := markedSharpEndFamilies (R.obj F) (R.obj G) K
    let v := a.trans (h.homEquiv.trans ((Iso.homCongr e.symm (Iso.refl (R.obj G))).trans b.symm))
    have hv (f : K ⟶ markedSharpDiagramEnd F G) : v f = f ≫ r := by
      apply b.injective
      change b (b.symm (e.hom ≫ R.map (a f) ≫ 𝟙 _)) = b (f ≫ r)
      rw [b.apply_symm_apply, Category.comp_id]
      exact (markedStrictSharpRestriction_family i F G f).symm
    have hfun : (fun f : K ⟶ markedSharpDiagramEnd F G ↦ f ≫ r) = v := funext (fun f ↦ (hv f).symm)
    rw [hfun]
    exact v.bijective
  let α := yoneda.map r
  let (K : SSet.{u}ᵒᵖ) : IsIso (α.app K) := (isIso_iff_bijective _).2 (hk K.unop)
  let : IsIso α := NatIso.isIso_of_isIso_app α
  exact isIso_of_reflects_iso r yoneda

/-- The exact identity sharp restriction is an isomorphism of the
original simplicial mapping spaces. -/
theorem markedSharpRestriction_identity_isIso {B : SmallSimplicialCategory.{u}} (F G : Dg B) :
    IsIso (markedSharpDiagramEndRestriction (𝟙 B) F G) := by
  let : (restrict (𝟙 B)).IsEquivalence := Functor.isEquivalence_of_iso (markedRestrictIdentityIso B).symm
  exact markedSharpRestriction_isIso_of_fullyFaithful (𝟙 B) F G (Functor.FullyFaithful.ofFullyFaithful _)

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
