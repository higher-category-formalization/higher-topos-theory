module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.GroupTheory.FinitelyPresentedGroup

import HigherToposTheory.Chapter5.FiniteNormalKernel

/-!
# Compact groups

[HTT Example 5.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=413), printed
p. 395 (April 9, 2017). Compactness here refers to filtered colimits in the ordinary
category of groups. For `GrpCat.{u}`, the indexing categories for preservation are `u`-small.

The forward implication lifts a finite presentation across the underlying filtered colimit of
sets. The converse first writes a group as the filtered union of its finitely generated
subgroups. Once the group has finitely many generators, it is the filtered colimit of the
quotients of a finite-rank free group by finite sets of relators. Compactness makes it a retract
of one of these quotients, and retracts of finitely presented groups are finitely presented.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace HigherToposTheory

private theorem exists_common_lifts {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {F : J ⥤ Type u} {c : Cocone F} (hc : IsColimit c) {A : Type*} [Finite A]
    (x : A → c.pt) : ∃ (j : J) (y : A → F.obj j), ∀ a, c.ι.app j (y a) = x a := by
  classical
  let _ := Fintype.ofFinite A
  choose j y hy using fun a ↦ Types.jointly_surjective_of_isColimit hc (x a)
  obtain ⟨k, hk⟩ := CategoryTheory.IsFiltered.sup_objs_exists (Finset.univ.image j)
  let f (a : A) : j a ⟶ k := (hk (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)).some
  refine ⟨k, fun a ↦ F.map (f a) (y a), fun a ↦ ?_⟩
  exact (ConcreteCategory.congr_hom (c.w (f a)) (y a)).trans (hy a)

private theorem exists_common_equality {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {F : J ⥤ Type u} {c : Cocone F} (hc : IsColimit c) {i : J} {A : Type*} [Finite A]
    (x y : A → F.obj i) (h : ∀ a, c.ι.app i (x a) = c.ι.app i (y a)) :
    ∃ (j : J) (f : i ⟶ j), ∀ a, F.map f (x a) = F.map f (y a) := by
  classical
  let _ := Fintype.ofFinite A
  suffices ∀ s : Finset A, ∃ (j : J) (f : i ⟶ j), ∀ a ∈ s, F.map f (x a) = F.map f (y a) by
    obtain ⟨j, f, hf⟩ := this Finset.univ
    exact ⟨j, f, fun a ↦ hf a (Finset.mem_univ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨i, 𝟙 i, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨j, f, hf⟩ := ih
      have e : c.ι.app j (F.map f (x a)) = c.ι.app j (F.map f (y a)) :=
        (ConcreteCategory.congr_hom (c.w f) (x a)).trans
          ((h a).trans (ConcreteCategory.congr_hom (c.w f) (y a)).symm)
      obtain ⟨k, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc _ _).mp e
      refine ⟨k, f ≫ g, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · simpa only [Functor.map_comp, types_comp_apply] using hg
      · simpa only [Functor.map_comp, types_comp_apply] using congrArg (F.map g) (hf b hb)

private theorem hom_eq_of_eq_on_generators {G H : GrpCat.{u}} {n : ℕ}
    {p : FreeGroup (Fin n) →* G} (hp : Function.Surjective p) {f g : G ⟶ H}
    (h : ∀ a, f (p (FreeGroup.of a)) = g (p (FreeGroup.of a))) : f = g := by
  apply GrpCat.hom_ext
  apply (MonoidHom.cancel_right hp).mp
  exact FreeGroup.ext_hom _ _ h

/-- The ordinary hom functor of a finitely presented group preserves small filtered colimits. -/
theorem groupCoyoneda_preservesFilteredColimits {G : GrpCat.{u}}
    (hG : Group.IsFinitelyPresented G) : PreservesFilteredColimits (coyoneda.obj (op G)) := by
  classical
  obtain ⟨n, p, hp, R, hR, hker⟩ := hG.out
  refine ⟨fun J _ _ ↦ ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  let t := (forget GrpCat).mapCocone c
  have ht : IsColimit t := isColimitOfPreserves (forget GrpCat) hc
  let C := coyoneda.obj (op G)
  refine Types.FilteredColimit.isColimitOf' _ (C.mapCocone c) ?_ ?_
  · intro f
    change G ⟶ c.pt at f
    obtain ⟨i, y, hy⟩ := exists_common_lifts ht (fun a : Fin n ↦ f (p (FreeGroup.of a)))
    let p' : FreeGroup (Fin n) →* F.obj i := FreeGroup.lift y
    have hcomp : (c.ι.app i).hom.comp p' = f.hom.comp p := by
      apply FreeGroup.ext_hom
      intro a
      have ha := hy a
      change (c.ι.app i).hom (y a) = f.hom (p (FreeGroup.of a)) at ha
      simpa [p'] using ha
    let _ : Finite R := hR
    have hrel (r : R) : t.ι.app i (p' r.1) = t.ι.app i (1 : F.obj i) := by
      change (c.ι.app i).hom (p' r.1) = (c.ι.app i).hom 1
      have hr : r.1 ∈ p.ker := hker ▸ Subgroup.subset_normalClosure r.2
      rw [map_one]
      exact (DFunLike.congr_fun hcomp r.1).trans (by simp [MonoidHom.mem_ker.mp hr])
    obtain ⟨j, g, hg⟩ := exists_common_equality ht (fun r : R ↦ p' r.1) (fun _ ↦ (1 : F.obj i)) hrel
    let p'' : FreeGroup (Fin n) →* F.obj j := (F.map g).hom.comp p'
    have hle : p.ker ≤ p''.ker := by
      rw [← hker]
      apply Subgroup.normalClosure_le_normal
      intro r hr
      have e := hg ⟨r, hr⟩
      change p'' r = (F.map g).hom 1 at e
      exact MonoidHom.mem_ker.mpr (e.trans (map_one _))
    let e := QuotientGroup.quotientKerEquivOfSurjective p hp
    let f' : G ⟶ F.obj j := GrpCat.ofHom
      ((QuotientGroup.lift p.ker p'' hle).comp e.symm.toMonoidHom)
    refine ⟨j, f', ?_⟩
    change f = f' ≫ c.ι.app j
    apply hom_eq_of_eq_on_generators hp
    intro a
    have he : e (QuotientGroup.mk (FreeGroup.of a)) = p (FreeGroup.of a) := rfl
    have hfac : f' (p (FreeGroup.of a)) = p'' (FreeGroup.of a) := by
      change (QuotientGroup.lift p.ker p'' hle) (e.symm (p (FreeGroup.of a))) = _
      rw [← he, e.symm_apply_apply, QuotientGroup.lift_mk]
    have hcol := ConcreteCategory.congr_hom (t.w g) (y a)
    change (c.ι.app j) ((F.map g) (y a)) = (c.ι.app i) (y a) at hcol
    change f (p (FreeGroup.of a)) = (c.ι.app j) (f' (p (FreeGroup.of a)))
    rw [hfac]
    refine (hy a).symm.trans ?_
    change (c.ι.app i) (y a) = (c.ι.app j) (p'' (FreeGroup.of a))
    rw [show p'' (FreeGroup.of a) = (F.map g) (y a) from
      congrArg (F.map g).hom FreeGroup.lift_apply_of]
    exact hcol.symm
  · intro i f g h
    change G ⟶ F.obj i at f g
    change f ≫ c.ι.app i = g ≫ c.ι.app i at h
    have he (a : Fin n) : t.ι.app i (f (p (FreeGroup.of a))) =
        t.ι.app i (g (p (FreeGroup.of a))) := ConcreteCategory.congr_hom h _
    obtain ⟨j, k, hk⟩ := exists_common_equality ht _ _ he
    refine ⟨j, k, ?_⟩
    change f ≫ F.map k = g ≫ F.map k
    exact hom_eq_of_eq_on_generators hp hk

/-- A finitely presented group is compact as an object of the category of groups. -/
theorem isFinitelyPresentable_of_finitelyPresentedGroup {G : GrpCat.{u}}
    (hG : Group.IsFinitelyPresented G) : IsFinitelyPresentable.{u} G :=
  isFinitelyPresentable_iff_preservesFilteredColimits.mpr (groupCoyoneda_preservesFilteredColimits hG)

private noncomputable def groupColimitOfUnderlying {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J] {F : J ⥤ GrpCat.{u}} {c : Cocone F}
    (hc : IsColimit ((forget GrpCat).mapCocone c)) : IsColimit c := by
  let _ : HasColimit F := ⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit F⟩
  let _ := reflectsColimit_of_reflectsIsomorphisms F (forget GrpCat)
  exact isColimitOfReflects (forget GrpCat) hc

private def generatedSubgroup (G : GrpCat.{u}) (s : Finset G) : Subgroup G :=
  Subgroup.closure (s : Set G)

private def generatedSubgroupDiagram (G : GrpCat.{u}) : Finset G ⥤ GrpCat.{u} where
  obj s := GrpCat.of (generatedSubgroup G s)
  map f := GrpCat.ofHom (Subgroup.inclusion (Subgroup.closure_mono (leOfHom f)))
  map_id _ := GrpCat.ext (fun _ ↦ rfl)
  map_comp _ _ := GrpCat.ext (fun _ ↦ rfl)

private def generatedSubgroupCocone (G : GrpCat.{u}) : Cocone (generatedSubgroupDiagram G) where
  pt := G
  ι.app s := GrpCat.ofHom (generatedSubgroup G s).subtype
  ι.naturality _ _ _ := GrpCat.ext (fun _ ↦ rfl)

private noncomputable def isColimit_generatedSubgroupCocone (G : GrpCat.{u}) :
    IsColimit (generatedSubgroupCocone G) := by
  classical
  apply groupColimitOfUnderlying
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    exact ⟨{x}, ⟨x, Subgroup.subset_closure (Finset.mem_singleton_self x)⟩, rfl⟩
  · intro s x y h
    have e : x = y := Subtype.ext h
    exact ⟨s, 𝟙 s, congrArg _ e⟩

private theorem groupFG_of_compact (G : GrpCat.{u}) [IsFinitelyPresentable.{u} G] : Group.FG G := by
  obtain ⟨s, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (isColimit_generatedSubgroupCocone G) (𝟙 G)
  refine Group.fg_iff.mpr ⟨s, top_unique ?_, s.finite_toSet⟩
  intro x _
  let y : generatedSubgroup G s := g x
  have hx := ConcreteCategory.congr_hom hg x
  change y.val = x at hx
  exact hx ▸ y.property

private def relatorSubgroup {A G : Type u} [Group A] [Group G] (p : A →* G)
    (s : Finset p.ker) : Subgroup A :=
  Subgroup.normalClosure (Subtype.val '' (s : Set p.ker))

private instance {A G : Type u} [Group A] [Group G] (p : A →* G) (s : Finset p.ker) :
    (relatorSubgroup p s).Normal := Subgroup.normalClosure_normal

private theorem relatorSubgroup_mono {A G : Type u} [Group A] [Group G] (p : A →* G) :
    Monotone (relatorSubgroup p) := fun _ _ h ↦ Subgroup.normalClosure_mono (Set.image_mono h)

private theorem relatorSubgroup_le_ker {A G : Type u} [Group A] [Group G] (p : A →* G)
    (s : Finset p.ker) : relatorSubgroup p s ≤ p.ker :=
  Subgroup.normalClosure_le_normal (by rintro _ ⟨x, _, rfl⟩; exact x.property)

private def relatorQuotientDiagram {A : Type u} [Group A] {G : GrpCat.{u}} (p : A →* G) :
    Finset p.ker ⥤ GrpCat.{u} where
  obj s := GrpCat.of (A ⧸ relatorSubgroup p s)
  map f := GrpCat.ofHom (QuotientGroup.map _ _ (MonoidHom.id A)
    (relatorSubgroup_mono p (leOfHom f)))
  map_id s := by
    apply GrpCat.ext
    exact fun x ↦ QuotientGroup.induction_on x (fun _ ↦ rfl)
  map_comp f g := by
    apply GrpCat.ext
    exact fun x ↦ QuotientGroup.induction_on x (fun _ ↦ rfl)

private def relatorQuotientCocone {A : Type u} [Group A] {G : GrpCat.{u}} (p : A →* G) :
    Cocone (relatorQuotientDiagram p) where
  pt := G
  ι.app s := GrpCat.ofHom (QuotientGroup.lift _ p (relatorSubgroup_le_ker p s))
  ι.naturality _ _ _ := by
    apply GrpCat.ext
    exact fun x ↦ QuotientGroup.induction_on x (fun _ ↦ rfl)

private noncomputable def isColimit_relatorQuotientCocone {A : Type u} [Group A]
    {G : GrpCat.{u}} {p : A →* G} (hp : Function.Surjective p) :
    IsColimit (relatorQuotientCocone p) := by
  classical
  apply groupColimitOfUnderlying
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro z
    obtain ⟨x, rfl⟩ := hp z
    exact ⟨∅, QuotientGroup.mk x, rfl⟩
  · intro s x y h
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (relatorSubgroup p s) x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (relatorSubgroup p s) y
    change p x = p y at h
    let r : p.ker := ⟨x / y, MonoidHom.mem_ker.mpr (by rw [map_div]; exact div_eq_one.mpr h)⟩
    let t := insert r s
    refine ⟨t, homOfLE (Finset.subset_insert r s), ?_⟩
    change (x : A ⧸ relatorSubgroup p t) = (y : A ⧸ relatorSubgroup p t)
    apply div_eq_one.mp
    rw [← QuotientGroup.mk_div, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure ⟨r, Finset.mem_insert_self r s, rfl⟩

private theorem finitelyPresented_of_retract {H G : GrpCat.{u}} [Group.IsFinitelyPresented H]
    (s : G ⟶ H) (r : H ⟶ G) (h : s ≫ r = 𝟙 G) : Group.IsFinitelyPresented G := by
  obtain ⟨_, p, hp, _⟩ := Group.IsFinitelyPresented.out (G := H)
  let : Group.FG H := Group.fg_of_surjective hp
  have hr : r.hom.comp s.hom = MonoidHom.id G :=
    MonoidHom.ext (ConcreteCategory.congr_hom h)
  exact Group.IsFinitelyPresented.of_surjective r.hom
    (fun x ↦ ⟨s x, DFunLike.congr_fun hr x⟩)
    (ker_isFinitelyNormallyGenerated_of_splitEpi r.hom s.hom hr)

/-- Compactness in the ordinary category of groups forces a finite group presentation. -/
theorem finitelyPresentedGroup_of_isFinitelyPresentable {G : GrpCat.{u}}
    (hG : IsFinitelyPresentable.{u} G) : Group.IsFinitelyPresented G := by
  let _ := hG
  obtain ⟨S, hS, p, hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp (groupFG_of_compact G)
  obtain ⟨s, f, hf⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (isColimit_relatorQuotientCocone hp) (𝟙 G)
  let _ : Finite S := hS
  let _ : Group.IsFinitelyPresented ((relatorQuotientDiagram p).obj s) :=
    Group.IsFinitelyPresented.quotient (relatorSubgroup p s)
      ⟨_, s.finite_toSet.image _, rfl⟩
  exact finitelyPresented_of_retract f ((relatorQuotientCocone p).ι.app s) hf

/-- A group is compact precisely when it is finitely presented, as in HTT Example 5.3.4.2. -/
theorem isFinitelyPresentable_iff_finitelyPresentedGroup (G : GrpCat.{u}) :
    IsFinitelyPresentable.{u} G ↔ Group.IsFinitelyPresented G :=
  ⟨finitelyPresentedGroup_of_isFinitelyPresentable, isFinitelyPresentable_of_finitelyPresentedGroup⟩

end HigherToposTheory
