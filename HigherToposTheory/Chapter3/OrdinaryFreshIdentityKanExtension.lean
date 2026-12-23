module

public import HigherToposTheory.Chapter3.OrdinaryFreshIdentityPresentation
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityPresentation
public import HigherToposTheory.Chapter3.OrdinaryFreshIdentityFunctor
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityFunctor
public import HigherToposTheory.Chapter1.FilteredOrdinaryNerve
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.FreshIdentity

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

abbrev semiInclusion := SemiSimplexCategory.toSimplexCategory.op

private def oldNerveUnit (C : Cat.{u, u}) :
    semiInclusion ⋙ nerve C ⟶ semiInclusion ⋙ nerve (FreshIdentity C) where
  app d := ↾fun a ↦ oldChain (n := d.unop.len) a
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    intro a
    let f := SemiSimplexCategory.toSimplexCategory.map k.unop
    change oldChain ((SimplexCategory.toCat.map f).toFunctor ⋙ a) =
      (SimplexCategory.toCat.map f).toFunctor ⋙ oldChain a
    exact oldChain_map_injective a f ((SimplexCategory.mono_iff_injective (f := f)).1 inferInstance)

private def oldNerveCell {C : Cat.{u, u}} {Y : SSet.{u}}
    (t : semiInclusion ⋙ nerve C ⟶ semiInclusion ⋙ Y) {n : ℕ}
    (a : ComposableArrows C n) : Δ[n] ⟶ Y :=
  SSet.yonedaEquiv.symm (t.app (op ⦋n⦌ₛ) a)

private theorem oldNerveCell_face {C : Cat.{u, u}} {Y : SSet.{u}}
    (t : semiInclusion ⋙ nerve C ⟶ semiInclusion ⋙ Y) {m n : ℕ}
    (k : ⦋m⦌ ⟶ ⦋n⦌) [Mono k] (a : ComposableArrows C n) :
    stdSimplex.map k ≫ oldNerveCell t a = oldNerveCell t ((SimplexCategory.toCat.map k).toFunctor ⋙ a) := by
  let f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ := SemiSimplexCategory.homOfMono k
  have hf : SemiSimplexCategory.toSimplexCategory.map f = k :=
    SemiSimplexCategory.toSimplexCategory_map_homOfMono k
  have h := ConcreteCategory.congr_hom (t.naturality f.op) a
  change t.app (op ⦋m⦌ₛ) ((SimplexCategory.toCat.map (SemiSimplexCategory.toSimplexCategory.map f)).toFunctor ⋙ a) =
    Y.map (SemiSimplexCategory.toSimplexCategory.map f).op (t.app (op ⦋n⦌ₛ) a) at h
  rw [hf] at h
  rw [oldNerveCell, oldNerveCell, SSet.yonedaEquiv_symm_naturality_left]
  exact congrArg SSet.yonedaEquiv.symm h.symm

private def oldNerveDesc {C : Cat.{u, u}} {Y : SSet.{u}}
    (t : semiInclusion ⋙ nerve C ⟶ semiInclusion ⋙ Y) : nerve (FreshIdentity C) ⟶ Y :=
  desc (fun a ↦ oldNerveCell t a) (fun {_ _} k _ a ↦ oldNerveCell_face t k a)

private theorem oldNerveDesc_fac {C : Cat.{u, u}} {Y : SSet.{u}}
    (t : semiInclusion ⋙ nerve C ⟶ semiInclusion ⋙ Y) :
    oldNerveUnit C ≫ whiskerLeft semiInclusion (oldNerveDesc t) = t := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨⟨n⟩, rfl⟩ := Opposite.op_surjective d
  have h := congrArg SSet.yonedaEquiv (chart_desc (fun a ↦ oldNerveCell t a) (fun {_ _} k _ a ↦ oldNerveCell_face t k a) a)
  rw [SSet.yonedaEquiv_comp, chart, oldNerveCell, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h

private theorem oldNerveDesc_unique {C : Cat.{u, u}} {Y : SSet.{u}}
    {f g : nerve (FreshIdentity C) ⟶ Y}
    (h : oldNerveUnit C ≫ whiskerLeft semiInclusion f =
      oldNerveUnit C ≫ whiskerLeft semiInclusion g) : f = g := by
  apply FreshIdentity.hom_ext
  intro n a
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌ₛ)) a
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, chart, Equiv.apply_symm_apply]
  exact h'

/-- The actual fresh nerve freely restores the degeneracies to the
underlying ordinary nerve restricted to the injective simplex operators. -/
private theorem isLeftKanExtension_oldNerveUnit (C : Cat.{u, u}) :
    (nerve (FreshIdentity C)).IsLeftKanExtension (oldNerveUnit C) := by
  constructor
  refine ⟨IsInitial.ofUniqueHom (fun t ↦ StructuredArrow.homMk (oldNerveDesc t.hom)
    (oldNerveDesc_fac t.hom)) ?_⟩
  intro t f
  apply StructuredArrow.hom_ext
  apply oldNerveDesc_unique
  exact f.w.trans (oldNerveDesc_fac t.hom).symm

abbrev semiRestrict : SSet.{u} ⥤ (SemiSimplexCategoryᵒᵖ ⥤ Type u) :=
  (Functor.whiskeringLeft _ _ _).obj semiInclusion

abbrev freshNerveOnCategories : Cat.{u, u} ⥤ SSet.{u} :=
  catFunctor.{u} ⋙ nerveFunctor.{u, u}

private def freshNerveLanIsoAt (C : Cat.{u, u}) :
    semiInclusion.lan.obj (semiRestrict.obj (nerve C)) ≅ freshNerveOnCategories.obj C := by
  change semiInclusion.lan.obj (semiInclusion ⋙ nerve C) ≅ nerve (FreshIdentity C)
  let : (nerve (FreshIdentity C)).IsLeftKanExtension (oldNerveUnit C) :=
    isLeftKanExtension_oldNerveUnit C
  exact Functor.leftKanExtensionUnique _ (semiInclusion.lanUnit.app (semiInclusion ⋙ nerve C)) _
    (oldNerveUnit C)

private theorem freshNerveLanIsoAt_fac (C : Cat.{u, u}) :
    semiInclusion.lanUnit.app (semiRestrict.obj (nerve C)) ≫
      whiskerLeft semiInclusion (freshNerveLanIsoAt C).hom = oldNerveUnit C := by
  let F := semiInclusion ⋙ nerve C
  let H := semiInclusion.lan.obj F
  let α := semiInclusion.lanUnit.app F
  let β := oldNerveUnit C
  let Y := nerve (FreshIdentity C)
  change α ≫ whiskerLeft semiInclusion
      (H.descOfIsLeftKanExtension α Y ((Iso.refl F).hom ≫ β)) = β
  exact (H.descOfIsLeftKanExtension_fac α Y ((Iso.refl F).hom ≫ β)).trans (Category.id_comp _)

private theorem oldNerveUnit_naturality {C D : Cat.{u, u}} (f : C ⟶ D) :
    semiRestrict.map (nerveFunctor.map f) ≫ oldNerveUnit D =
      oldNerveUnit C ≫ whiskerLeft semiInclusion (freshNerveOnCategories.map f) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  change oldChain (a ⋙ f.toFunctor) = oldChain a ⋙ mapFunctor f.toFunctor
  exact oldChain_comp a f.toFunctor

/-- The actual fresh nerve is the left Kan extension of the ordinary
nerve restricted to the injective simplex operators. -/
def freshNerveLanIso :
    (nerveFunctor.{u, u} ⋙ semiRestrict) ⋙ semiInclusion.lan ≅ freshNerveOnCategories.{u} :=
  NatIso.ofComponents freshNerveLanIsoAt (by
    intro C D f
    let F := semiRestrict.obj (nerve C)
    let G := semiRestrict.obj (nerve D)
    let t := semiRestrict.map (nerveFunctor.map f)
    let α := semiInclusion.lanUnit.app F
    let β := semiInclusion.lanUnit.app G
    let a := (freshNerveLanIsoAt C).hom
    let b := (freshNerveLanIsoAt D).hom
    let g := freshNerveOnCategories.map f
    change semiInclusion.lan.map t ≫ b = a ≫ g
    apply Functor.hom_ext_of_isLeftKanExtension (semiInclusion.lan.obj F) α
    have ht : t ≫ β = α ≫ whiskerLeft semiInclusion (semiInclusion.lan.map t) :=
      semiInclusion.lanUnit.naturality t
    calc
      α ≫ whiskerLeft semiInclusion (semiInclusion.lan.map t ≫ b) =
          t ≫ (β ≫ whiskerLeft semiInclusion b) := by
        rw [whiskerLeft_comp, ← Category.assoc, ← ht, Category.assoc]
      _ = t ≫ oldNerveUnit D := congrArg (t ≫ ·) (freshNerveLanIsoAt_fac D)
      _ = oldNerveUnit C ≫ whiskerLeft semiInclusion g := oldNerveUnit_naturality f
      _ = α ≫ whiskerLeft semiInclusion (a ≫ g) := by
        rw [whiskerLeft_comp, ← Category.assoc, freshNerveLanIsoAt_fac])

/-- The genuine fresh nerve preserves filtered colimits of ordinary
categories, without changing the original arrows in its cells. -/
theorem freshNerve_preservesFilteredColimitsOfShape {J : Type u} [SmallCategory J]
    [IsFiltered J] : PreservesColimitsOfShape J freshNerveOnCategories.{u} := by
  let := preservesColimitsOfShape_ordinaryNerve.{u} (J := J)
  let : semiInclusion.lan.IsLeftAdjoint := (semiInclusion.lanAdjunction (H := Type u)).isLeftAdjoint
  exact preservesColimitsOfShape_of_natIso freshNerveLanIso

end

end HigherToposTheory.FreshIdentity
