module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Spectral.Basic
public import HigherToposTheory.Chapter7.SpectralValuativeQuotient

/-!
# Descent of sheaves of sets along the spectral separated quotient

Set-valued prerequisite for the last sentence of
[HTT Remark 7.3.6.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=804):
for sheaves of sets, the inverse image along the separated quotient is fully faithful, and
its essential image is described by a condition on stalks, called `Overconvergent` here.

## Summary

Let `X` be a spectral space (only compactness, quasi-separatedness and a basis of compact
opens are used), `p : X ⟶ Y` a continuous closed map to a Hausdorff space, and `η : Y → X` a function (not assumed continuous) such that
`p (η y) = y` and `η (p x) ⤳ x` for every `x`, so that `η y` generizes every point
of the fibre over `y`; in particular `p` is surjective. Write `p⁻¹ ⊣ p_*` for Mathlib's adjunction
`TopCat.Sheaf.pullbackPushforwardAdjunction` on sheaves of `Type u`.

1. **Unit** (`unit_isIso`): the unit `G ⟶ p_* p⁻¹ G` is an isomorphism for every
   sheaf `G` on `Y`, so `p⁻¹` is fully faithful (`pullbackFullyFaithful`).
2. **Counit** (`counit_isIso_iff`, `counit_isIso_iff_bijective`): the counit
   `p⁻¹ p_* F ⟶ F` at a sheaf `F` on `X` is an isomorphism if and only if every
   specialization map `F_x ⟶ F_{η (p x)}` of stalks is bijective (`Overconvergent`).
3. **Essential image** (`mem_essImage_pullback_iff`): a sheaf on `X` is isomorphic to
   the inverse image of a sheaf on `Y` if and only if it is overconvergent.
4. **Separated quotient** (`valuativeQuotient_unit_isIso`,
   `valuativeQuotient_mem_essImage_iff`, …): the same for the separated quotient
   `SpectralValuativeQuotient.projMap` of a spectral space whose generizations form
   chains, with `η = genericOf`.

The proof goes through stalks. The comparison `stalkComparison` of the stalk of `G`
at `p x` with the stalk of `p⁻¹ G` at `x` is built from the unit of the chosen
adjunction, and is an isomorphism (`isIso_stalkComparison`). Its composite with the
stalk of the counit is `stalkPushforward` (`stalkComparison_counit`). The topological
input is that, for overconvergent `F`, the germ map `(p_* F)_y ⟶ F_{η y}` is bijective
(`stalkPushforward_generic_bijective`, from `stalkPushforward_injective_of_specializes` and
`stalkPushforward_surjective_of_specializes`).
Surjectivity glues finitely many compact-open representatives; the overlaps where they
fail to agree have closed images missing `y` (`finite_bad_overlap_shrink`).

## Attribution

This module follows Yonoha's sketch in the body of
[Hub #4079](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4079). Draft code from
Yonoha's comments on that issue was adapted as follows.

- [Yonoha's finite-overlap lemma](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4079#issuecomment-8024213746): `finite_bad_overlap_shrink`,
  and the route through stalk naturality behind `stalkComparison_specializes`.
- [Yonoha's unit/counit draft](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4079#issuecomment-8029503534), §1–2:
  `stalkPushforward_natural`, `stalkComparison`, `constructedAdjunction`,
  `constructedAdjunction_unit`, `stalkComparison_natural`, `stalkComparison_specializes`,
  `stalkComparison_counit`, `isIso_stalkComparison`, `Overconvergent`,
  `isIso_stalkSpecializes_of_eq`, `overconvergent_pullback`, `Overconvergent.of_iso`,
  `counit_isIso_iff`, `isIso_of_isIso_pullback_map` and `unit_isIso`, and the routes for
  `pullbackFullyFaithful` and `mem_essImage_pullback_iff`.
- [Yonoha's unit/counit draft](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4079#issuecomment-8029503534), §3:
  `stalkPushforward_injective_of_specializes`.
- [Yonoha's gluing draft](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4079#issuecomment-8029885156):
  `stalkPushforward_surjective_of_specializes` and `stalkPushforward_generic_bijective`.

## Scope boundary

Only sheaves of sets (`Type u`) are treated. The space-valued assertion of Remark
7.3.6.12 and Proposition 7.3.6.10 are not addressed. Neither is the comparison of
`Overconvergent` with the classical definition of overconvergence by strict
neighbourhoods.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat Set Topology

universe u v w

namespace HigherToposTheory.SpectralQuotientSheafDescent

/-! ### Finitely many bad overlaps -/

/-- Let `p` be a continuous closed map to a Hausdorff space. Given finitely many opens
`U i` covering the fibre over `y`, with compact pairwise intersections, and open sets
`E i j` containing the part of the fibre in `U i ∩ U j`, some open `V ∋ y` has
inverse image covered by the `U i`, and on it each `U i ∩ U j` lies in `E i j`.

Adapted from [Yonoha's finite-overlap lemma](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4079#issuecomment-8024213746). -/
theorem finite_bad_overlap_shrink {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {ι : Type w} [Finite ι] (p : X → Y) (hp : Continuous p) (hc : IsClosedMap p)
    (y : Y) (U : ι → Set X) (E : ι → ι → Set X)
    (hU : ∀ i, IsOpen (U i))
    (hE : ∀ i j, IsOpen (E i j))
    (hcompact : ∀ i j, IsCompact (U i ∩ U j))
    (hcover : p ⁻¹' {y} ⊆ ⋃ i, U i)
    (hagree : ∀ i j, (p ⁻¹' {y} ∩ (U i ∩ U j)) ⊆ E i j) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      p ⁻¹' V ⊆ ⋃ i, U i ∧
      ∀ i j, p ⁻¹' V ∩ (U i ∩ U j) ⊆ E i j := by
  classical
  let B0 : Set Y := p '' (⋃ i, U i)ᶜ
  let B (i j : ι) : Set Y := p '' ((U i ∩ U j) \ E i j)
  have hB0 : IsClosed B0 := hc _ (isOpen_iUnion hU).isClosed_compl
  have hB (i j : ι) : IsClosed (B i j) :=
    (((hcompact i j).diff (hE i j)).image hp).isClosed
  let V := (B0 ∪ ⋃ i, ⋃ j, B i j)ᶜ
  refine ⟨V, (hB0.union (isClosed_iUnion_of_finite fun i ↦
    isClosed_iUnion_of_finite (hB i))).isOpen_compl, ?_, ?_, ?_⟩
  · change y ∉ B0 ∪ ⋃ i, ⋃ j, B i j
    rintro (h0 | h1)
    · obtain ⟨x, hx, hxy⟩ := h0
      exact hx (hcover (by simpa using hxy))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h1
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      obtain ⟨x, hx, hxy⟩ := hj
      exact hx.2 (hagree i j ⟨by simpa using hxy, hx.1⟩)
  · intro x hx
    by_contra hn
    exact hx (Or.inl ⟨x, hn, rfl⟩)
  · intro i j x hx
    by_contra hn
    exact hx.1 (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ⟨x, ⟨hx.2, hn⟩, rfl⟩⟩⟩))

noncomputable section

/-! ### The stalks of the inverse image -/

section Stalks

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false in
/-- `stalkPushforward` is natural in the presheaf. -/
theorem stalkPushforward_natural {F G : X.Presheaf (Type u)} (a : F ⟶ G) (x : X) :
    (TopCat.Presheaf.stalkFunctor (Type u) (p x)).map
        ((TopCat.Presheaf.pushforward (Type u) p).map a) ≫ G.stalkPushforward (Type u) p x =
      F.stalkPushforward (Type u) p x ≫ (TopCat.Presheaf.stalkFunctor (Type u) x).map a := by
  apply ((TopCat.Presheaf.pushforward (Type u) p).obj F).stalk_hom_ext
  intro U hx
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, TopCat.Presheaf.stalkPushforward_germ,
    TopCat.Presheaf.stalkPushforward_germ_assoc, TopCat.Presheaf.stalkFunctor_map_germ]
  rfl

/-- The map from the stalk of `B` at `p x` to the stalk of `p⁻¹ B` at `x`: the stalk at
`p x` of the unit of `pullbackPushforwardAdjunction`, followed by `stalkPushforward`. -/
@[expose] def stalkComparison (B : Y.Sheaf (Type u)) (x : X) :
    B.presheaf.stalk (p x) ⟶ ((TopCat.Sheaf.pullback (Type u) p).obj B).presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor (Type u) (p x)).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).unit.app B).hom ≫
    ((TopCat.Sheaf.pullback (Type u) p).obj B).presheaf.stalkPushforward (Type u) p x

set_option backward.isDefEq.respectTransparency false in
theorem stalkComparison_natural {B B' : Y.Sheaf (Type u)} (a : B ⟶ B') (x : X) :
    (TopCat.Presheaf.stalkFunctor (Type u) (p x)).map a.hom ≫ stalkComparison p B' x =
      stalkComparison p B x ≫
        (TopCat.Presheaf.stalkFunctor (Type u) x).map
          ((TopCat.Sheaf.pullback (Type u) p).map a).hom := by
  have h := congrArg (fun b => b.hom)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).unit.naturality a)
  change a.hom ≫ ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).unit.app B').hom =
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).unit.app B).hom ≫
      (TopCat.Presheaf.pushforward (Type u) p).map ((TopCat.Sheaf.pullback (Type u) p).map a).hom
    at h
  unfold stalkComparison
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_comp,
    Category.assoc, stalkPushforward_natural p, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem stalkComparison_specializes (B : Y.Sheaf (Type u)) {z x : X} (h : z ⤳ x) :
    stalkComparison p B x ≫ ((TopCat.Sheaf.pullback (Type u) p).obj B).presheaf.stalkSpecializes h =
      B.presheaf.stalkSpecializes (p.hom.map_specializes h) ≫ stalkComparison p B z := by
  unfold stalkComparison
  rw [Category.assoc, ← TopCat.Presheaf.stalkSpecializes_stalkPushforward, ← Category.assoc]
  exact (TopCat.Presheaf.stalkSpecializes_stalkFunctor_map
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).unit.app B).hom
    (p.hom.map_specializes h)).symm =≫ _ |>.trans (Category.assoc _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The stalk comparison followed by the stalk of the counit is `stalkPushforward`. -/
theorem stalkComparison_counit (F : X.Sheaf (Type u)) (x : X) :
    stalkComparison p ((TopCat.Sheaf.pushforward (Type u) p).obj F) x ≫
        (TopCat.Presheaf.stalkFunctor (Type u) x).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).counit.app F).hom =
      F.presheaf.stalkPushforward (Type u) p x := by
  have h := congrArg (fun b => b.hom)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).right_triangle_components F)
  change ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).unit.app
      ((TopCat.Sheaf.pushforward (Type u) p).obj F)).hom ≫
    (TopCat.Presheaf.pushforward (Type u) p).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).counit.app F).hom = 𝟙 _ at h
  unfold stalkComparison
  rw [Category.assoc, ← stalkPushforward_natural p, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, h]
  erw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The adjunction of Mathlib's explicit construction of the sheaf pullback, by a left Kan
extension followed by sheafification. -/
abbrev constructedAdjunction :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (Opens.map p) (Type u) (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

set_option backward.isDefEq.respectTransparency false in
theorem constructedAdjunction_unit (B : Y.Sheaf (Type u)) :
    ((constructedAdjunction p).unit.app B).hom =
      (TopCat.Presheaf.pullbackPushforwardAdjunction (Type u) p).unit.app B.1 ≫
        (TopCat.Presheaf.pushforward (Type u) p).map (CategoryTheory.toSheafify
          (Opens.grothendieckTopology X) ((TopCat.Presheaf.pullback (Type u) p).obj B.1)) := by
  have h := Adjunction.map_restrictFullyFaithful_unit_app
    (((Opens.map p).op.lanAdjunction (Type u)).comp
      (sheafificationAdjunction (Opens.grothendieckTopology X) (Type u)))
    (fullyFaithfulSheafToPresheaf _ _) (Functor.FullyFaithful.id _)
    (L := Functor.sheafPullbackConstruction.sheafPullback (Opens.map p) (Type u)
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))
    (R := (Opens.map p).sheafPushforwardContinuous (Type u)
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))
    (Iso.refl _) (Iso.refl _) B
  simp [Adjunction.comp_unit_app, sheafificationAdjunction_unit_app] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The stalk comparison is an isomorphism. The proof compares the chosen adjunction with
Mathlib's explicit construction through `TopCat.Sheaf.pullbackIso`, whose unit is computed by
`Adjunction.unit_leftAdjointUniq_hom_app`. -/
theorem isIso_stalkComparison (B : Y.Sheaf (Type u)) (x : X) :
    IsIso (stalkComparison p B x) := by
  let α := (TopCat.Sheaf.pullbackIso (Type u) p).hom.app B
  have hu := congrArg (fun b => b.hom)
    (Adjunction.unit_leftAdjointUniq_hom_app
      (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p) (constructedAdjunction p) B)
  change ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).unit.app B).hom ≫
      (TopCat.Presheaf.pushforward (Type u) p).map α.hom =
    ((constructedAdjunction p).unit.app B).hom at hu
  have hc :
      stalkComparison p B x ≫ (TopCat.Presheaf.stalkFunctor (Type u) x).map α.hom =
        (TopCat.Presheaf.stalkPullbackIso (Type u) p B.1 x).hom ≫
          (TopCat.Presheaf.stalkFunctor (Type u) x).map (CategoryTheory.toSheafify
            (Opens.grothendieckTopology X) ((TopCat.Presheaf.pullback (Type u) p).obj B.1)) := by
    unfold stalkComparison
    rw [Category.assoc, ← stalkPushforward_natural p, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, hu, constructedAdjunction_unit p,
      CategoryTheory.Functor.map_comp, Category.assoc]
    erw [stalkPushforward_natural p]
    rfl
  have : IsIso ((TopCat.Presheaf.stalkFunctor (Type u) x).map (CategoryTheory.toSheafify
      (Opens.grothendieckTopology X) ((TopCat.Presheaf.pullback (Type u) p).obj B.1))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (Type u)
      ((TopCat.Presheaf.pullback (Type u) p).obj B.1)
  have : IsIso ((TopCat.Presheaf.stalkFunctor (Type u) x).map α.hom) := by
    change IsIso ((TopCat.Presheaf.stalkFunctor (Type u) x).map
      ((TopCat.Sheaf.forget (Type u) X).map α))
    infer_instance
  have : IsIso (stalkComparison p B x ≫ (TopCat.Presheaf.stalkFunctor (Type u) x).map α.hom) := by
    rw [hc]
    infer_instance
  exact IsIso.of_isIso_comp_right (stalkComparison p B x)
    ((TopCat.Presheaf.stalkFunctor (Type u) x).map α.hom)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image along a surjection reflects isomorphisms. -/
theorem isIso_of_isIso_pullback_map (hsurj : Function.Surjective p)
    {B B' : Y.Sheaf (Type u)} (a : B ⟶ B') [IsIso ((TopCat.Sheaf.pullback (Type u) p).map a)] :
    IsIso a := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  have : IsIso ((TopCat.Sheaf.pullback (Type u) p).map a).hom := by
    change IsIso ((TopCat.Sheaf.forget (Type u) X).map ((TopCat.Sheaf.pullback (Type u) p).map a))
    infer_instance
  have : IsIso ((TopCat.Presheaf.stalkFunctor (Type u) x).map
      ((TopCat.Sheaf.pullback (Type u) p).map a).hom) := Functor.map_isIso _ _
  have := isIso_stalkComparison p B x
  have := isIso_stalkComparison p B' x
  have : IsIso ((TopCat.Presheaf.stalkFunctor (Type u) (p x)).map a.hom ≫
      stalkComparison p B' x) := by
    rw [stalkComparison_natural]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (stalkComparison p B' x)

end Stalks

/-! ### The germ map at the generic point -/

section GenericGerm

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false in
/-- If `p` is closed and the specialization maps from the fibre through `z` to `z` are
injective, then the germ map `(p_* F)_{p z} ⟶ F_z` is injective.

Adapted from [Yonoha's unit/counit draft](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4079#issuecomment-8029503534), §3. -/
theorem stalkPushforward_injective_of_specializes (hc : IsClosedMap p)
    (F : X.Sheaf (Type u)) (z : X) (hs : ∀ x : X, p x = p z → z ⤳ x)
    (hi : ∀ (x : X) (hx : p x = p z), Function.Injective (F.presheaf.stalkSpecializes (hs x hx))) :
    Function.Injective (F.presheaf.stalkPushforward (Type u) p z) := by
  intro a b hab
  obtain ⟨U, hU, s, rfl⟩ :=
    ((TopCat.Presheaf.pushforward (Type u) p).obj F.presheaf).exists_germ_eq a
  obtain ⟨V, hV, t, rfl⟩ :=
    ((TopCat.Presheaf.pushforward (Type u) p).obj F.presheaf).exists_germ_eq b
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply] at hab
  erw [TopCat.Presheaf.stalkPushforward_germ, TopCat.Presheaf.stalkPushforward_germ] at hab
  let U' := (Opens.map p).obj U
  let V' := (Opens.map p).obj V
  let I := {W : Opens X // ∃ hW₁ : W ≤ U', ∃ hW₂ : W ≤ V',
    F.presheaf.map (homOfLE hW₁).op s = F.presheaf.map (homOfLE hW₂).op t}
  let E : Opens X := ⨆ i : I, i.val
  have hE (x : X) (hx : p x = p z) : x ∈ E := by
    have h₁ : x ∈ U' := by change p x ∈ U; rwa [hx]
    have h₂ : x ∈ V' := by change p x ∈ V; rwa [hx]
    have hh : F.presheaf.germ U' x h₁ s = F.presheaf.germ V' x h₂ t := by
      apply hi x hx
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        TopCat.Presheaf.germ_stalkSpecializes, TopCat.Presheaf.germ_stalkSpecializes]
      exact hab
    obtain ⟨W, hW, k₁, k₂, hk⟩ := F.presheaf.germ_eq x h₁ h₂ s t hh
    exact Opens.mem_iSup.2 ⟨⟨W, k₁.le, k₂.le, hk⟩, hW⟩
  let W₀ : Opens Y := ⟨(p '' ((E : Set X)ᶜ))ᶜ, (hc _ E.isOpen.isClosed_compl).isOpen_compl⟩
  let W := W₀ ⊓ (U ⊓ V)
  have hz0 : p z ∈ W₀ := by
    rintro ⟨x, hx, h⟩
    exact hx (hE x h)
  have hzW : p z ∈ W := ⟨hz0, hU, hV⟩
  have hWE : (Opens.map p).obj W ≤ E := by
    intro x hx
    by_contra hn
    exact hx.1 ⟨x, hn, rfl⟩
  let k₁ : W ⟶ U := homOfLE (inf_le_right.trans inf_le_left)
  let k₂ : W ⟶ V := homOfLE (inf_le_right.trans inf_le_right)
  have heq : ((TopCat.Presheaf.pushforward (Type u) p).obj F.presheaf).map k₁.op s =
      ((TopCat.Presheaf.pushforward (Type u) p).obj F.presheaf).map k₂.op t := by
    apply TopCat.Presheaf.section_ext F ((Opens.map p).obj W)
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hWE hx)
    obtain ⟨hiU, hiV, his⟩ := i.property
    change F.presheaf.germ _ x hx (F.presheaf.map ((Opens.map p).map k₁).op s) =
      F.presheaf.germ _ x hx (F.presheaf.map ((Opens.map p).map k₂).op t)
    rw [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply]
    exact F.presheaf.germ_ext i.val hi (homOfLE hiU) (homOfLE hiV) his
  exact ((TopCat.Presheaf.pushforward (Type u) p).obj F.presheaf).germ_ext W hzW k₁ k₂ heq

end GenericGerm

section GenericGermSurj

set_option backward.isDefEq.respectTransparency false in
/-- Let `X` be spectral (compact, quasi-separated, with a basis of compact opens), `p`
closed with Hausdorff target, and suppose the specialization maps from the fibre through
`z` to `z` are bijective. Then the germ map `(p_* F)_{p z} ⟶ F_z` is surjective. -/
theorem stalkPushforward_surjective_of_specializes
    {X Y : TopCat.{u}} [CompactSpace X] [PrespectralSpace X]
    [QuasiSeparatedSpace X] [T2Space Y]
    (p : X ⟶ Y) (hc : IsClosedMap p)
    (F : X.Sheaf (Type u)) (z : X)
    (hs : ∀ (x : X), p x = p z → z ⤳ x)
    (hbij : ∀ (x : X) (hx : p x = p z),
      Function.Bijective (F.presheaf.stalkSpecializes (hs x hx))) :
    Function.Surjective (F.presheaf.stalkPushforward (Type u) p z) := by
  classical
  intro a
  let I := {x : X // p x = p z}
  have hRep : ∀ x : I, ∃ (U : Opens X) (hx : x.val ∈ U)
      (_ : IsCompact (U : Set X)) (s : F.presheaf.obj (op U)),
      F.presheaf.germ U z ((hs x.val x.property).mem_open U.isOpen hx) s = a := by
    intro x
    obtain ⟨b, hb⟩ := (hbij x.val x.property).2 a
    obtain ⟨U, hx, hUc, s, hgs⟩ :=
      TopCat.Presheaf.exists_mem_germ_eq_of_isBasis
        (PrespectralSpace.isBasis_opens X) F.presheaf x.val b
    refine ⟨U, hx, hUc, s, ?_⟩
    have hraw := ConcreteCategory.congr_hom
      (F.presheaf.germ_stalkSpecializes hx (hs x.val x.property)) s
    change F.presheaf.stalkSpecializes (hs x.val x.property)
        (F.presheaf.germ U x.val hx s) =
      F.presheaf.germ U z ((hs x.val x.property).mem_open U.isOpen hx) s at hraw
    rw [hgs, hb] at hraw
    exact hraw.symm
  choose U hmem hcompact s hg using hRep
  have hcov : p ⁻¹' ({p z} : Set Y) ⊆ ⋃ i : I, (U i : Set X) := by
    intro x hx
    have hxp : p x = p z := by simpa using hx
    exact Set.mem_iUnion.2 ⟨⟨x, hxp⟩, hmem ⟨x, hxp⟩⟩
  have hcf : IsCompact (p ⁻¹' ({p z} : Set Y)) :=
    (isClosed_singleton.preimage p.hom.continuous).isCompact
  obtain ⟨T, hT⟩ := hcf.elim_finite_subcover
    (fun i : I ↦ (U i : Set X)) (fun i ↦ (U i).isOpen) hcov
  let J := ↥T
  let U' : J → Opens X := fun i ↦ U i.val
  let s' : ∀ i : J, F.presheaf.obj (op (U' i)) := fun i ↦ s i.val
  have hcov' : p ⁻¹' ({p z} : Set Y) ⊆ ⋃ i : J, (U' i : Set X) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hT hx)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  let EqIndex (i j : J) := {W : Opens X //
    ∃ (ki : W ⟶ U' i) (kj : W ⟶ U' j),
      F.presheaf.map ki.op (s' i) = F.presheaf.map kj.op (s' j)}
  let E (i j : J) : Opens X := ⨆ W : EqIndex i j, W.val
  have hE_germ (i j : J) (x : X)
      (hxi : x ∈ U' i) (hxj : x ∈ U' j) (hex : x ∈ E i j) :
      F.presheaf.germ (U' i) x hxi (s' i) = F.presheaf.germ (U' j) x hxj (s' j) := by
    obtain ⟨W, hxW⟩ := Opens.mem_iSup.1 hex
    obtain ⟨ki, kj, hij⟩ := W.property
    exact F.presheaf.germ_ext W.val hxW ki kj hij
  have hagree : ∀ i j : J,
      (p ⁻¹' ({p z} : Set Y) ∩ ((U' i : Set X) ∩ (U' j : Set X))) ⊆
        (E i j : Set X) := by
    intro i j x hx
    have hxp : p x = p z := by simpa using hx.1
    have hgi : F.presheaf.stalkSpecializes (hs x hxp)
        (F.presheaf.germ (U' i) x hx.2.1 (s' i)) = a := by
      rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
      exact hg i.val
    have hgj : F.presheaf.stalkSpecializes (hs x hxp)
        (F.presheaf.germ (U' j) x hx.2.2 (s' j)) = a := by
      rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
      exact hg j.val
    have hh := (hbij x hxp).1 (hgi.trans hgj.symm)
    obtain ⟨W, hxW, ki, kj, he⟩ :=
      F.presheaf.germ_eq x hx.2.1 hx.2.2 (s' i) (s' j) hh
    exact Opens.mem_iSup.2 ⟨⟨W, ki, kj, he⟩, hxW⟩
  have hci (i j : J) : IsCompact ((U' i : Set X) ∩ (U' j : Set X)) :=
    (hcompact i.val).inter_of_isOpen (hcompact j.val) (U' i).isOpen (U' j).isOpen
  obtain ⟨V, hVo, hzV, hpre, hpreE⟩ := finite_bad_overlap_shrink
    (fun x : X ↦ p x) p.hom.continuous hc (p z)
    (fun i : J ↦ (U' i : Set X)) (fun i j : J ↦ (E i j : Set X))
    (fun i ↦ (U' i).isOpen) (fun i j ↦ (E i j).isOpen)
    hci hcov' hagree
  let VY : Opens Y := ⟨V, hVo⟩
  let VX : Opens X := (Opens.map p).obj VY
  let W (i : J) : Opens X := VX ⊓ U' i
  let wU (i : J) : W i ⟶ U' i := homOfLE inf_le_right
  let wV (i : J) : W i ⟶ VX := homOfLE inf_le_left
  let t (i : J) : F.presheaf.obj (op (W i)) := F.presheaf.map (wU i).op (s' i)
  have hWcover : VX ≤ iSup W := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hpre hx)
    exact Opens.mem_iSup.2 ⟨i, hx, hi⟩
  have hCompat : TopCat.Presheaf.IsCompatible F.presheaf W t := by
    intro i j
    apply TopCat.Presheaf.section_ext F (W i ⊓ W j)
    intro x hx
    have hi : x ∈ W i := hx.1
    have hj : x ∈ W j := hx.2
    have he : x ∈ E i j := hpreE i j ⟨hi.1, hi.2, hj.2⟩
    simp only [t, TopCat.Presheaf.germ_res_apply]
    exact hE_germ i j x hi.2 hj.2 he
  obtain ⟨gl, hgl, -⟩ := TopCat.Sheaf.existsUnique_gluing' F W VX wV hWcover t hCompat
  have hzVX : z ∈ VX := hzV
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hWcover hzVX)
  refine ⟨((TopCat.Presheaf.pushforward (Type u) p).obj F.presheaf).germ VY (p z) hzV gl, ?_⟩
  rw [← ConcreteCategory.comp_apply]
  erw [TopCat.Presheaf.stalkPushforward_germ]
  change F.presheaf.germ VX z hzVX gl = a
  calc
    F.presheaf.germ VX z hzVX gl = F.presheaf.germ (W i) z hi (t i) := by
      rw [← hgl i, TopCat.Presheaf.germ_res_apply]
    _ = F.presheaf.germ (U' i) z hi.2 (s' i) :=
      F.presheaf.germ_res_apply (wU i) z hi (s' i)
    _ = a := hg i.val

end GenericGermSurj

/-! ### Descent along a closed surjection with generic fibres -/

section Descent

variable {X Y : TopCat.{u}} (p : X ⟶ Y) (η : Y → X) (hgen : ∀ x : X, η (p x) ⤳ x)

/-- A sheaf on `X` is overconvergent if each specialization map `F_x ⟶ F_{η (p x)}`
of stalks is an isomorphism. -/
@[expose] def Overconvergent (F : X.Sheaf (Type u)) : Prop :=
  ∀ x : X, IsIso (F.presheaf.stalkSpecializes (hgen x))

theorem overconvergent_iff_bijective (F : X.Sheaf (Type u)) :
    Overconvergent p η hgen F ↔
      ∀ x : X, Function.Bijective (F.presheaf.stalkSpecializes (hgen x)) :=
  forall_congr' fun _ ↦ isIso_iff_bijective _

private theorem isIso_stalkSpecializes_of_eq {Z : TopCat.{u}} (F : Z.Presheaf (Type u))
    {x y : Z} (h : x ⤳ y) (e : x = y) : IsIso (F.stalkSpecializes h) := by
  subst y
  rw [Subsingleton.elim h (specializes_refl x), TopCat.Presheaf.stalkSpecializes_refl]
  infer_instance

/-- Inverse images of sheaves on `Y` are overconvergent. -/
theorem overconvergent_pullback (hη : ∀ y, p (η y) = y) (B : Y.Sheaf (Type u)) :
    Overconvergent p η hgen ((TopCat.Sheaf.pullback (Type u) p).obj B) := by
  intro x
  have := isIso_stalkComparison p B x
  have := isIso_stalkComparison p B (η (p x))
  have : IsIso (B.presheaf.stalkSpecializes (p.hom.map_specializes (hgen x))) :=
    isIso_stalkSpecializes_of_eq _ _ (hη (p x))
  have : IsIso (stalkComparison p B x ≫
      ((TopCat.Sheaf.pullback (Type u) p).obj B).presheaf.stalkSpecializes (hgen x)) := by
    rw [stalkComparison_specializes]
    infer_instance
  exact IsIso.of_isIso_comp_left (stalkComparison p B x) _

set_option backward.isDefEq.respectTransparency false in
/-- Overconvergence is invariant under isomorphism. -/
theorem Overconvergent.of_iso {F G : X.Sheaf (Type u)} (a : F ⟶ G) [IsIso a]
    (hF : Overconvergent p η hgen F) : Overconvergent p η hgen G := by
  intro x
  have : IsIso a.hom := by
    change IsIso ((TopCat.Sheaf.forget (Type u) X).map a)
    infer_instance
  have := hF x
  have : IsIso ((TopCat.Presheaf.stalkFunctor (Type u) x).map a.hom ≫
      G.presheaf.stalkSpecializes (hgen x)) := by
    rw [← TopCat.Presheaf.stalkSpecializes_stalkFunctor_map]
    infer_instance
  have : IsIso ((TopCat.Presheaf.stalkFunctor (Type u) x).map a.hom) := Functor.map_isIso _ _
  exact IsIso.of_isIso_comp_left ((TopCat.Presheaf.stalkFunctor (Type u) x).map a.hom) _

variable [CompactSpace X] [PrespectralSpace X] [QuasiSeparatedSpace X] [T2Space Y]

/-- For overconvergent `F`, the germ map `(p_* F)_y ⟶ F_{η y}` is bijective. -/
theorem stalkPushforward_generic_bijective (hη : ∀ y, p (η y) = y) (hc : IsClosedMap p)
    (F : X.Sheaf (Type u))
    (hF : Overconvergent p η hgen F) (y : Y) :
    Function.Bijective (F.presheaf.stalkPushforward (Type u) p (η y)) := by
  have hs : ∀ x : X, p x = p (η y) → η y ⤳ x := fun x hx ↦ by
    have := hgen x
    rwa [hx, hη] at this
  have hb : ∀ (x : X) (hx : p x = p (η y)),
      Function.Bijective (F.presheaf.stalkSpecializes (hs x hx)) := by
    intro x hx
    have key : ∀ (w : X) (h₁ : w ⤳ x), w = η y → IsIso (F.presheaf.stalkSpecializes h₁) →
        Function.Bijective (F.presheaf.stalkSpecializes (hs x hx)) := by
      rintro w h₁ rfl hi
      exact (isIso_iff_bijective _).1 hi
    exact key _ (hgen x) (by rw [hx, hη]) (hF x)
  exact ⟨stalkPushforward_injective_of_specializes p hc F (η y) hs (fun x hx ↦ (hb x hx).1),
    stalkPushforward_surjective_of_specializes p hc F (η y) hs hb⟩

set_option backward.isDefEq.respectTransparency false in
/-- The counit `p⁻¹ p_* F ⟶ F` is an isomorphism if and only if `F` is overconvergent. -/
theorem counit_isIso_iff (hη : ∀ y, p (η y) = y) (hc : IsClosedMap p) (F : X.Sheaf (Type u)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).counit.app F) ↔
      Overconvergent p η hgen F := by
  constructor
  · intro h
    exact Overconvergent.of_iso p η hgen
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).counit.app F)
      (overconvergent_pullback p η hgen hη ((TopCat.Sheaf.pushforward (Type u) p).obj F))
  · intro hF
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2
    intro x
    have := hF x
    have : IsIso (F.presheaf.stalkPushforward (Type u) p (η (p x))) :=
      (isIso_iff_bijective _).2
        (stalkPushforward_generic_bijective p η hgen hη hc F hF (p x))
    have : IsIso (((TopCat.Presheaf.pushforward (Type u) p).obj F.presheaf).stalkSpecializes
        (p.hom.map_specializes (hgen x))) :=
      isIso_stalkSpecializes_of_eq _ _ (hη (p x))
    have : IsIso (F.presheaf.stalkPushforward (Type u) p x ≫
        F.presheaf.stalkSpecializes (hgen x)) := by
      rw [← TopCat.Presheaf.stalkSpecializes_stalkPushforward]
      infer_instance
    have : IsIso (F.presheaf.stalkPushforward (Type u) p x) :=
      IsIso.of_isIso_comp_right _ (F.presheaf.stalkSpecializes (hgen x))
    have := isIso_stalkComparison p ((TopCat.Sheaf.pushforward (Type u) p).obj F) x
    have : IsIso (stalkComparison p ((TopCat.Sheaf.pushforward (Type u) p).obj F) x ≫
        (TopCat.Presheaf.stalkFunctor (Type u) x).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).counit.app F).hom) := by
      rw [stalkComparison_counit]
      infer_instance
    exact IsIso.of_isIso_comp_left
      (stalkComparison p ((TopCat.Sheaf.pushforward (Type u) p).obj F) x) _

/-- The counit at `F` is an isomorphism if and only if every specialization map
`F_x ⟶ F_{η (p x)}` is bijective. -/
theorem counit_isIso_iff_bijective (hη : ∀ y, p (η y) = y) (hc : IsClosedMap p)
    (F : X.Sheaf (Type u)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).counit.app F) ↔
      ∀ x : X, Function.Bijective (F.presheaf.stalkSpecializes (hgen x)) :=
  (counit_isIso_iff p η hgen hη hc F).trans (overconvergent_iff_bijective p η hgen F)

include hgen in
/-- The unit `G ⟶ p_* p⁻¹ G` is an isomorphism. -/
theorem unit_isIso (hη : ∀ y, p (η y) = y) (hc : IsClosedMap p) (B : Y.Sheaf (Type u)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).unit.app B) := by
  have : IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).counit.app
      ((TopCat.Sheaf.pullback (Type u) p).obj B)) :=
    (counit_isIso_iff p η hgen hη hc _).2 (overconvergent_pullback p η hgen hη B)
  have : IsIso ((TopCat.Sheaf.pullback (Type u) p).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).unit.app B) ≫
      (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).counit.app
        ((TopCat.Sheaf.pullback (Type u) p).obj B)) := by
    erw [(TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).left_triangle_components B]
    exact IsIso.id _
  have : IsIso ((TopCat.Sheaf.pullback (Type u) p).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).unit.app B)) :=
    IsIso.of_isIso_comp_right _ ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).counit.app
        ((TopCat.Sheaf.pullback (Type u) p).obj B))
  exact isIso_of_isIso_pullback_map p (fun y ↦ ⟨η y, hη y⟩) _

include hgen in
theorem isIso_unit (hη : ∀ y, p (η y) = y) (hc : IsClosedMap p) :
    IsIso (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).unit :=
  (NatTrans.isIso_iff_isIso_app _).2 (unit_isIso p η hgen hη hc)

include hgen in
/-- The inverse image `p⁻¹` is fully faithful. -/
def pullbackFullyFaithful (hη : ∀ y, p (η y) = y) (hc : IsClosedMap p) :
    (TopCat.Sheaf.pullback (Type u) p).FullyFaithful :=
  have := isIso_unit p η hgen hη hc
  (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).fullyFaithfulLOfIsIsoUnit

/-- A sheaf on `X` lies in the essential image of `p⁻¹` if and only if it is
overconvergent. -/
theorem mem_essImage_pullback_iff (hη : ∀ y, p (η y) = y) (hc : IsClosedMap p)
    (F : X.Sheaf (Type u)) :
    (TopCat.Sheaf.pullback (Type u) p).essImage F ↔ Overconvergent p η hgen F := by
  have hff := pullbackFullyFaithful p η hgen hη hc
  have := hff.full
  have := hff.faithful
  rw [← (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) p).isIso_counit_app_iff_mem_essImage]
  exact counit_isIso_iff p η hgen hη hc F

end Descent

/-! ### The separated quotient of a spectral space -/

section ValuativeQuotient

open HigherToposTheory.SpectralValuativeQuotient

variable {X : Type u} [TopologicalSpace X] [SpectralSpace X] (L : GenerizationsChain X)

/-- The separated quotient map `SpectralValuativeQuotient.projMap` as a morphism of
`TopCat`, via `SpectralValuativeQuotient.nativeMap`. -/
abbrev valuativeQuotientMap :
    TopCat.of X ⟶ TopCat.of (Space (genericExists_of_quasiSober (X := X)) L) :=
  nativeMap (projMap (genericExists_of_quasiSober (X := X)) L)

theorem valuativeQuotient_proj_genericOf (q : Space (genericExists_of_quasiSober (X := X)) L) :
    valuativeQuotientMap L (genericOf (genericExists_of_quasiSober (X := X)) L q) = q :=
  proj_genericOf _ L q

theorem valuativeQuotient_genericOf_specializes (x : X) :
    genericOf (genericExists_of_quasiSober (X := X)) L (valuativeQuotientMap L x) ⤳ x :=
  fiber_generic _ L _ x rfl

/-- The unit of `p⁻¹ ⊣ p_*` along the separated quotient is an isomorphism. -/
theorem valuativeQuotient_unit_isIso
    (B : (TopCat.of (Space (genericExists_of_quasiSober (X := X)) L)).Sheaf (Type u)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) (valuativeQuotientMap L)).unit.app
      B) :=
  have := (spectral_quotient_compact_t2 L).2
  unit_isIso _ _ (valuativeQuotient_genericOf_specializes L)
    (valuativeQuotient_proj_genericOf L) (spectral_proj_isClosedMap L) B

/-- The counit along the separated quotient is an isomorphism at `F` if and only if every
specialization map from `F_x` to the stalk at the generic point of its fibre is
bijective. -/
theorem valuativeQuotient_counit_isIso_iff (F : (TopCat.of X).Sheaf (Type u)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u)
        (valuativeQuotientMap L)).counit.app F) ↔
      ∀ x : X, Function.Bijective
        (F.presheaf.stalkSpecializes (valuativeQuotient_genericOf_specializes L x)) :=
  have := (spectral_quotient_compact_t2 L).2
  counit_isIso_iff_bijective _ _ (valuativeQuotient_genericOf_specializes L)
    (valuativeQuotient_proj_genericOf L) (spectral_proj_isClosedMap L) F

/-- The inverse image along the separated quotient is fully faithful. -/
def valuativeQuotientPullbackFullyFaithful :
    (TopCat.Sheaf.pullback (Type u) (valuativeQuotientMap L)).FullyFaithful :=
  have := (spectral_quotient_compact_t2 L).2
  pullbackFullyFaithful _ _ (valuativeQuotient_genericOf_specializes L)
    (valuativeQuotient_proj_genericOf L) (spectral_proj_isClosedMap L)

/-- A sheaf of sets on `X` is the inverse image of a sheaf on the separated quotient if and
only if it is overconvergent. -/
theorem valuativeQuotient_mem_essImage_iff (F : (TopCat.of X).Sheaf (Type u)) :
    (TopCat.Sheaf.pullback (Type u) (valuativeQuotientMap L)).essImage F ↔
      Overconvergent _ _ (valuativeQuotient_genericOf_specializes L) F :=
  have := (spectral_quotient_compact_t2 L).2
  mem_essImage_pullback_iff _ _ (valuativeQuotient_genericOf_specializes L)
    (valuativeQuotient_proj_genericOf L) (spectral_proj_isClosedMap L) F

end ValuativeQuotient

end

end HigherToposTheory.SpectralQuotientSheafDescent
