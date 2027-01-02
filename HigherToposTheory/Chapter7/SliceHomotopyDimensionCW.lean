module

public import HigherToposTheory.Chapter1.RealizedCWComplexes
public import HigherToposTheory.Chapter7.LocallyHomotopyDimension
public import HigherToposTheory.Chapter7.SkeletonConnectivity

import HigherToposTheory.Chapter1.MappingPathFactorization
import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.BasedKanMappingLoops

/-!
# Homotopy dimension of slices of spaces and CW complexes

This file proves the equivalence (1) ⇔ (2) of
[HTT Example 7.2.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=736): for a Kan
complex `X` and `n ≥ -1`, the ∞-topos `𝒮/X` has homotopy dimension at most `n` exactly when `|X|`
is a retract, up to homotopy, of a CW complex of dimension at most `n`.

## Main results

* `hasHomotopyDimensionLE_slice_iff_forall_section`: the slice over `x` has homotopy dimension at
  most `n` exactly when every `n`-connective morphism to `x` has a section up to homotopy.
* `IsHomotopyRetractOfCWComplex`: condition (2), with the CW complexes of Mathlib.
* `hasHomotopyDimensionLE_slice_spaces_iff`: (1) ⇔ (2) in HTT Example 7.2.1.4.
* `exists_skeleton_retraction_of_hasHomotopyDimensionLE`: a retraction onto the realization of
  the actual `(n + 1)`-skeleton, for every natural-number dimension bound.
* `hasHomotopyDimensionLE_slice_spaces_of_homotopyEquiv`: the bound for `X` with `|X|` homotopy
  equivalent to a CW complex of dimension at most `n`, that is, (3) implies (1).
* `hasHomotopyDimensionLE_slice_spaces_bot_iff`: the case `n = -1`, which means that `X` is empty.
* `IsHomotopyRetractOfCWComplex.contractibleSpace`: for `n = 0`, a path connected space which
  satisfies (2) is contractible.

## The proof

If every `n`-connective map to `X` has a section up to homotopy, apply this to the inclusion of the
`n`-skeleton of `X`, after passing to the singular complexes of the realizations. Conversely,
replace an `n`-connective map `Y ⟶ X` by the mapping path fibration of `|Y| ⟶ |X|`, lift the
retraction `K ⟶ |X|` cell by cell, and compose with `|X| ⟶ K`.

The source remarks that for `n ≠ 2` both conditions are equivalent to (3), that `|X|` is homotopy
equivalent to a CW complex of dimension at most `n`. It refers to Wall for that. Only the
implication from (3) is proved here.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal HasSimplicialHomotopyInverse arrowEndpoint
  curry_arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Homotopy dimension of slices -/

private theorem exists_section_of_edge_eq {C : SSet.{v}} {x y y' : C _⦋0⦌} {p : Edge y x}
    {q : Edge y' x} (h : p.edge = q.edge)
    (hs : ∃ s : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y, s ≫ homMk p = 𝟙 _) :
    ∃ s : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y', s ≫ homMk q = 𝟙 _ := by
  obtain rfl : y = y' := p.src_eq.symm.trans ((congrArg _ h).trans q.src_eq)
  obtain rfl : p = q := Edge.ext h
  exact hs

private theorem isIso_homMk_overVertexEdgeStruct_id {C : SSet.{v}} [C.Quasicategory]
    (x : C _⦋0⦌) : IsIso (homMk (overVertexEdgeStruct x (overcategoryVertex (Edge.id x)))) := by
  refine isIso_homMk_of_edge_eq (Edge.id x) _
    (overVertexEdgeStruct_overcategoryVertex (Edge.id x)).symm ?_
  rw [HomotopyCategory.homMk_id]
  infer_instance

/-- **Homotopy dimension of a slice.** The slice over `x` has homotopy dimension at most `n` exactly
when every `n`-connective morphism `y ⟶ x` has a section in the homotopy category. The existence of
geometric realizations is used to compare connectivity in the slice and in `C`. -/
theorem hasHomotopyDimensionLE_slice_iff_forall_section {C : SSet.{v}} [C.Quasicategory]
    (hColim : ∀ p : (simplexCategoryNerve.{v}).op ⟶ C, ∃ c, IsInfinityColimit p c) (x : C _⦋0⦌)
    (n : WithBot ℕ) :
    HasHomotopyDimensionLE (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C))
        (overcategoryVertex (Edge.id x)) n ↔
      ∀ (y : C _⦋0⦌) (p : Edge y x), IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) p →
        ∃ s : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y, s ≫ homMk p = 𝟙 _ := by
  let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)
  have ht := isIso_homMk_overVertexEdgeStruct_id x
  -- Connectivity of an edge of the slice to the final object.
  have hconn (z : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌)
      (f : Edge z (overcategoryVertex (Edge.id x))) (n : WithBot (WithTop ℕ)) :
      IsNConnective n f ↔ IsNConnective n (overVertexEdgeStruct x z) := by
    rw [isNConnective_iff_map_sliceProjection _ hColim]
    refine isNConnective_iff_of_commSq (Iso.refl _) (asIso (homMk (overVertexEdgeStruct x _))) ?_ n
    rw [asIso_hom, Iso.refl_hom, Category.id_comp]
    exact overEdge_comp_homMk x f
  constructor
  · intro h y p hp
    let z := overcategoryVertex p
    have hz : (overVertexEdgeStruct x z).edge = p.edge := overVertexEdgeStruct_overcategoryVertex p
    obtain ⟨g, h₁, h₀⟩ := (isFinal_overcategoryVertex_id x).exists_hom z
    obtain ⟨e⟩ := h z (Edge.mk g h₁ h₀)
      ((hconn z _ _).2 ((isNConnective_iff_of_edge_eq hz _).2 hp))
    refine exists_section_of_edge_eq hz ⟨inv (homMk (overVertexEdgeStruct x _)) ≫
      homMk (e.map (simplicialOvercategoryProjection _)), ?_⟩
    rw [Category.assoc, IsIso.inv_comp_eq, Category.comp_id]
    exact overEdge_comp_homMk x e
  · intro h z f hf
    obtain ⟨s, hs⟩ := h _ _ ((hconn z f _).1 hf)
    let F := overHomotopyFunctor x
    let k : F.obj (HomotopyCategory.mk (overcategoryVertex (Edge.id x))) ⟶
        F.obj (HomotopyCategory.mk z) :=
      Over.homMk (homMk (overVertexEdgeStruct x (overcategoryVertex (Edge.id x))) ≫ s)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans (Category.comp_id _)))
    obtain ⟨l, -⟩ := F.map_surjective k
    obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom l
    exact ⟨e⟩

/-! ### Homotopies of maps of spaces -/

/-- Homotopic maps of Kan complexes agree in the homotopy category of `spaces`. -/
private theorem homMk_spacesEdgeOfHom_eq_of_homotopy {X Y : KanCat.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f.hom g.hom) :
    homMk (spacesEdgeOfHom f) = homMk (spacesEdgeOfHom g) := by
  let : Y.obj.KanComplex := Y.property
  let P : KanCat.{u} := KanCat.of ((ihom (Δ[1] : SSet.{u})).obj Y.obj)
  let ev (i : Fin 2) : P ⟶ Y := ObjectProperty.homMk (arrowEndpoint Y.obj i)
  let c : Y ⟶ P := ObjectProperty.homMk (curry (CartesianMonoidalCategory.snd _ _))
  have hc (i : Fin 2) : c ≫ ev i = 𝟙 Y := by
    refine ObjectProperty.hom_ext _ ?_
    change curry _ ≫ arrowEndpoint Y.obj i = 𝟙 _
    rw [curry_arrowEndpoint, LeanFormalizations.Quasicategories.leftCylinderEndpoint,
      CartesianMonoidalCategory.lift_snd]
  have hc' (i : Fin 2) : homMk (spacesEdgeOfHom c) ≫ homMk (spacesEdgeOfHom (ev i)) = 𝟙 _ := by
    rw [← homMk_spacesEdgeOfHom_comp, hc, homMk_spacesEdgeOfHom_id]
  have := isIso_homMk_spacesEdgeOfHom (ev 0)
    (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (LeanFormalizations.Quasicategories.rlp_monomorphisms_sourceEndpoint Y.obj))
  have hev : homMk (spacesEdgeOfHom (ev 0)) = homMk (spacesEdgeOfHom (ev 1)) := by
    have h : homMk (spacesEdgeOfHom c) = inv (homMk (spacesEdgeOfHom (ev 0))) :=
      (cancel_mono (homMk (spacesEdgeOfHom (ev 0)))).1 ((hc' 0).trans (IsIso.inv_hom_id _).symm)
    have h₁ := hc' 1
    rw [h, IsIso.inv_comp_eq, Category.comp_id] at h₁
    exact h₁.symm
  let γ : X ⟶ P := ObjectProperty.homMk (curry ((β_ _ _).hom ≫ H.h))
  have hγ₀ : γ ≫ ev 0 = f := by
    refine ObjectProperty.hom_ext _ ?_
    change curry _ ≫ arrowEndpoint Y.obj 0 = _
    rw [curry_arrowEndpoint]
    exact H.h₀
  have hγ₁ : γ ≫ ev 1 = g := by
    refine ObjectProperty.hom_ext _ ?_
    change curry _ ≫ arrowEndpoint Y.obj 1 = _
    rw [curry_arrowEndpoint]
    exact H.h₁
  rw [← hγ₀, ← hγ₁, homMk_spacesEdgeOfHom_comp, homMk_spacesEdgeOfHom_comp, hev]

private theorem exists_homMk_eq {x y : spaces.{u} _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : ∃ e : Edge x y, homMk e = φ :=
  exists_edge_of_homotopyCategory_hom φ

/-- A section in the homotopy category of spaces is given by a map of Kan complexes which is a
section up to homotopy. -/
private theorem exists_homotopy_of_section {X Y : KanCat.{u}} (p : Y ⟶ X)
    (h : ∃ s : HomotopyCategory.mk (spaces.ofKan X) ⟶ HomotopyCategory.mk (spaces.ofKan Y),
      s ≫ homMk (spacesEdgeOfHom p) = 𝟙 _) :
    ∃ s : X ⟶ Y, Nonempty (SSet.Homotopy (s ≫ p).hom (𝟙 X.obj)) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨e, rfl⟩ := exists_homMk_eq s
  let g : X ⟶ Y := spacesHom e
  have hg : spacesEdgeOfHom g = e := spacesEdgeOfHom_spacesHom e
  rw [← hg, ← homMk_spacesEdgeOfHom_comp] at hs
  -- `g ≫ p` is the identity in the homotopy category, hence it is a homotopy equivalence.
  have hi : IsIso (homMk (spacesEdgeOfHom (g ≫ p))) := by
    rw [hs]
    infer_instance
  obtain ⟨t, -, ht⟩ := hasSimplicialHomotopyInverse_of_isIso_homMk _ hi
  exact ⟨ObjectProperty.homMk t ≫ g, ht⟩

/-! ### CW complexes of bounded dimension -/

/-- `Z` is a retract, in the homotopy category of topological spaces, of a CW complex all of whose
cells have dimension at most `n`. The CW complex `K` is a relative cell complex over the empty space
in the sense of Mathlib, which attaches cells of dimension `j` in step `j`. The retraction is given
by continuous maps `s : Z ⟶ K` and `r : K ⟶ Z` such that `r ∘ s` is homotopic to the identity. If
`Z` is itself a CW complex, for example the realization of a simplicial set, then this says that `Z`
is a retract of `K` in the homotopy category `H` of CW complexes. The bound `n` is `⊥`, which stands
for `-1` and forces `K` to be empty, or a natural number. -/
@[expose] def IsHomotopyRetractOfCWComplex (Z : TopCat.{u}) (n : WithBot ℕ) : Prop :=
  ∃ (K : TopCat.{u}) (c : TopCat.CWComplex K), (∀ e : c.Cells, ((e.j : ℕ) : WithBot ℕ) ≤ n) ∧
    ∃ (s : Z ⟶ K) (r : K ⟶ Z), (s ≫ r).hom.Homotopic (ContinuousMap.id Z)

private theorem hasLiftingProperty_of_attachCells {α : Type*} {A B : α → TopCat.{u}}
    {g : ∀ a, A a ⟶ B a} {X₁ X₂ : TopCat.{u}} {f : X₁ ⟶ X₂}
    (c : HomotopicalAlgebra.AttachCells.{u} g f) {E Z : TopCat.{u}} (q : E ⟶ Z)
    (h : ∀ k : c.ι, HasLiftingProperty (g (c.π k)) q) : HasLiftingProperty f q := by
  let c' : HomotopicalAlgebra.AttachCells.{u} (fun k : c.ι ↦ g (c.π k)) f :=
    ⟨c.ι, id, c.cofan₁, c.cofan₂, c.isColimit₁, c.isColimit₂, c.m, c.hm, c.g₁, c.g₂, c.isPushout⟩
  let W : MorphismProperty TopCat.{u} := MorphismProperty.ofHoms fun _ : Unit ↦ q
  have hg : MorphismProperty.ofHoms (fun k : c.ι ↦ g (c.π k)) ≤ W.llp := by
    rintro _ _ _ ⟨k⟩ _ _ _ ⟨⟨⟩⟩
    exact h k
  exact MorphismProperty.pushouts_le_iff.2 (MorphismProperty.coproducts_le_iff.2 hg) _
    c'.pushouts_coproducts _ ⟨⟨⟩⟩

/-- Maps out of a CW complex of dimension at most `n` lift along every map which lifts the boundary
inclusions `∂Dʲ ⟶ Dʲ` for `j ≤ n`. -/
private theorem hasLiftingProperty_of_cells {K : TopCat.{u}} (c : TopCat.CWComplex K)
    {n : WithBot ℕ} (hc : ∀ e : c.Cells, ((e.j : ℕ) : WithBot ℕ) ≤ n) {E Z : TopCat.{u}} (q : E ⟶ Z)
    (hq : ∀ j : ℕ, (j : WithBot ℕ) ≤ n →
      HasLiftingProperty (TopCat.diskBoundaryInclusion.{u} j) q) :
    HasLiftingProperty (initial.to K) q := by
  let W : MorphismProperty TopCat.{u} := MorphismProperty.ofHoms fun _ : Unit ↦ q
  have hW {A B : TopCat.{u}} (f : A ⟶ B) : W.llp f ↔ HasLiftingProperty f q := by
    refine ⟨fun h ↦ h _ ⟨⟨⟩⟩, ?_⟩
    rintro h _ _ _ ⟨⟨⟩⟩
    exact h
  have h : W.llp.TransfiniteCompositionOfShape ℕ (initial.to K) :=
    { c.toTransfiniteCompositionOfShape with
      map_mem j hj := (hW _).2 (hasLiftingProperty_of_attachCells (c.attachCells j hj) q
        fun k ↦ hq j (hc ⟨j, hj, k⟩)) }
  exact (hW _).1 (W.llp.transfiniteCompositionsOfShape_le _ _ h.mem)

/-- The realization of the subcomplex generated by the simplices of dimension less than `d` has only
cells of dimension less than `d`. -/
private theorem lt_of_cells_skeleton (X : SSet.{u}) (d : ℕ)
    (e : (realizationCW (X.skeleton d : SSet.{u})).Cells) : e.j < d := by
  let s := realizationCWCellsEquiv _ e
  have h : s.dim = e.j := realizationCWCellsEquiv_dim _ e
  rw [← h]
  have hs := (Subcomplex.mem_nonDegenerate_iff _ _).1 s.nonDegenerate
  exact (X.mem_skeleton_obj_iff_of_nonDegenerate ⟨_, hs⟩ d).1 s.simplex.2

/-! ### The equivalence -/

/-- The unit `X ⟶ Sing |X|` for a Kan complex `X`. -/
private def unitKan (X : KanCat.{u}) : X ⟶ singularKan.obj (toTop.obj X.obj) :=
  ObjectProperty.homMk (sSetTopAdj.unit.app X.obj)

private theorem isIso_homMk_unitKan (X : KanCat.{u}) :
    IsIso (homMk (spacesEdgeOfHom (unitKan X))) :=
  isIso_homMk_spacesEdgeOfHom_of_weakEquivalence _ (simplicialGeometricWeakEquivalences_unit _)

private theorem unitKan_naturality {X Y : KanCat.{u}} (f : X ⟶ Y) :
    f ≫ unitKan Y = unitKan X ≫ singularKan.map (toTop.map f.hom) :=
  ObjectProperty.hom_ext _ (sSetTopAdj.unit.naturality f.hom)

/-- Retraction onto the actual skeleton: a section of the connective skeleton inclusion in
the homotopy category of spaces yields a continuous right homotopy inverse after realization. -/
private theorem exists_skeleton_retraction_of_forall_section (X : KanCat.{u}) (n : WithBot ℕ)
    (d : ℕ) (hd : ∀ k : ℕ, ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤
      n.map (fun k : ℕ ↦ (k : WithTop ℕ)) → k < d)
    (h : ∀ (y : spaces.{u} _⦋0⦌) (p : Edge y (spaces.ofKan X)),
      IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) p →
        ∃ s : HomotopyCategory.mk (spaces.ofKan X) ⟶ HomotopyCategory.mk y, s ≫ homMk p = 𝟙 _) :
    ∃ s : toTop.obj X.obj ⟶ toTop.obj (X.obj.skeleton d : SSet.{u}),
      (s ≫ toTop.map (X.obj.skeleton d).ι).hom.Homotopic (ContinuousMap.id _) := by
  let ι := (X.obj.skeleton d).ι
  let j := singularKan.map (toTop.map ι)
  have hj := isNConnective_singularKan_map_skeleton X.obj hd
  have hu := isIso_homMk_unitKan X
  -- The inclusion of the skeleton, as a morphism to `X`.
  obtain ⟨p, hp⟩ := exists_homMk_eq
    (homMk (spacesEdgeOfHom j) ≫ inv (homMk (spacesEdgeOfHom (unitKan X))))
  have hpj : homMk p ≫ homMk (spacesEdgeOfHom (unitKan X)) = homMk (spacesEdgeOfHom j) := by
    rw [hp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨s, hs⟩ := h _ p ((isNConnective_iff_of_commSq (Iso.refl _)
    (asIso (homMk (spacesEdgeOfHom (unitKan X))))
      (hpj.trans (Category.id_comp (homMk (spacesEdgeOfHom j))).symm) _).2 hj)
  -- The section, as a map of Kan complexes and then as a continuous map.
  obtain ⟨t, ⟨H⟩⟩ := exists_homotopy_of_section j
    ⟨inv (homMk (spacesEdgeOfHom (unitKan X))) ≫ s, by
      refine (congrArg (_ ≫ ·) hpj.symm).trans ?_
      rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, IsIso.inv_hom_id]⟩
  let a : X.obj ⟶ TopCat.toSSet.obj (toTop.obj (X.obj.skeleton d : SSet.{u})) :=
    (unitKan X ≫ t).hom
  refine ⟨(sSetTopAdj.homEquiv _ _).symm a, ?_⟩
  refine (homotopic_iff_singularAdjoint (_ ≫ _) (𝟙 _)).2 ?_
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_id]
  exact LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_precomp
    (sSetTopAdj.unit.app X.obj) H

/-- If every `n`-connective map to `X` has a section up to homotopy, then so does the inclusion of
the `n`-skeleton of `X`, after realization. -/
private theorem isHomotopyRetractOfCWComplex_of_forall_section (X : KanCat.{u}) (n : WithBot ℕ)
    (h : ∀ (y : spaces.{u} _⦋0⦌) (p : Edge y (spaces.ofKan X)),
      IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) p →
        ∃ s : HomotopyCategory.mk (spaces.ofKan X) ⟶ HomotopyCategory.mk y, s ≫ homMk p = 𝟙 _) :
    IsHomotopyRetractOfCWComplex (toTop.obj X.obj) n := by
  obtain ⟨d, hd, hd'⟩ : ∃ d : ℕ, (∀ k : ℕ, ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤
      n.map (fun k : ℕ ↦ (k : WithTop ℕ)) → k < d) ∧ ∀ k < d, (k : WithBot ℕ) ≤ n := by
    induction n with
    | bot => exact ⟨0, fun k hk ↦ absurd hk (by simp), by simp⟩
    | coe n =>
      refine ⟨n + 1, fun k hk ↦ ?_, fun k hk ↦ WithBot.coe_le_coe.2 (Nat.le_of_lt_succ hk)⟩
      exact Nat.lt_succ_of_le (WithTop.coe_le_coe.1 (WithBot.coe_le_coe.1 hk))
  obtain ⟨s, H⟩ := exists_skeleton_retraction_of_forall_section X n d hd h
  exact ⟨_, realizationCW (X.obj.skeleton d : SSet.{u}),
    fun e ↦ hd' _ (lt_of_cells_skeleton _ _ e), s, toTop.map (X.obj.skeleton d).ι, H⟩

/-- **Explicit skeleton retraction for all `n : ℕ`.** If `𝒮/X` has homotopy dimension at most `n`,
then the realization of the inclusion `X.skeleton (n + 1) ↪ X` (whose cells have dimension at most
`n`) admits a continuous right homotopy inverse `|X| ⟶ |X.skeleton (n + 1)|`. This exports the
canonical skeleton domination needed by both the `n = 1` graph argument and Wall's `n ≥ 3`
stabilization argument for HTT Example 7.2.1.4. -/
theorem exists_skeleton_retraction_of_hasHomotopyDimensionLE (X : KanCat.{u}) (n : ℕ)
    (h : HasHomotopyDimensionLE
      (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      (overcategoryVertex (Edge.id (spaces.ofKan X))) n) :
    ∃ s : toTop.obj X.obj ⟶ toTop.obj (X.obj.skeleton (n + 1) : SSet.{u}),
      (s ≫ toTop.map (X.obj.skeleton (n + 1)).ι).hom.Homotopic (ContinuousMap.id _) := by
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op :=
    small_simplexCategoryNerve_op
  have hsec := (hasHomotopyDimensionLE_slice_iff_forall_section
    exists_isInfinityColimit_spaces (spaces.ofKan X) n).1 h
  have hd : ∀ k : ℕ, ((k : WithTop ℕ) : WithBot (WithTop ℕ)) ≤
      ((n : WithBot ℕ).map (fun k : ℕ ↦ (k : WithTop ℕ))) → k < n + 1 := fun k hk ↦
    Nat.lt_succ_of_le (WithTop.coe_le_coe.1 (WithBot.coe_le_coe.1 hk))
  exact exists_skeleton_retraction_of_forall_section X n (n + 1) hd hsec

/-- If `|X|` is a retract of a CW complex of dimension at most `n`, then every `n`-connective map to
`X` has a section up to homotopy. -/
private theorem exists_section_of_isHomotopyRetractOfCWComplex {X Y : KanCat.{u}} (n : WithBot ℕ)
    (h : IsHomotopyRetractOfCWComplex (toTop.obj X.obj) n) (p : Y ⟶ X)
    (hp : IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ))) (spacesEdgeOfHom p)) :
    ∃ s : HomotopyCategory.mk (spaces.ofKan X) ⟶ HomotopyCategory.mk (spaces.ofKan Y),
      s ≫ homMk (spacesEdgeOfHom p) = 𝟙 _ := by
  obtain ⟨K, c, hc, s, r, ⟨H⟩⟩ := h
  let f := toTop.map p.hom
  -- Replace `|Y| ⟶ |X|` by a fibration.
  let q := mappingPathEnd f
  let i := mappingPathIncl f
  have hiq : i ≫ q = f := mappingPathIncl_end f
  have hi : IsWeakHomotopyEquivalence i.hom := by
    rw [← mappingPathHomotopyEquiv_toFun]
    exact isWeakHomotopyEquivalence_of_homotopyInverse (mappingPathHomotopyEquiv f).toFun
      (mappingPathHomotopyEquiv f).invFun (mappingPathHomotopyEquiv f).left_inv.some
      (mappingPathHomotopyEquiv f).right_inv.some
  have hi' : simplicialGeometricWeakEquivalences (singularKan.map i).hom :=
    (singular_map_weakEquivalence_iff i).2 hi
  have hid : simplicialGeometricWeakEquivalences (singularKan.map (𝟙 (toTop.obj X.obj))).hom :=
    (singular_map_weakEquivalence_iff (𝟙 (toTop.obj X.obj))).2 (isWeakHomotopyEquivalence_id _)
  have hf : IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ)))
      (spacesEdgeOfHom (singularKan.map f)) :=
    (isNConnective_spacesEdgeOfHom_iff_of_weakEquivalences (unitKan Y) (unitKan X)
      (unitKan_naturality p) (simplicialGeometricWeakEquivalences_unit _)
      (simplicialGeometricWeakEquivalences_unit _) _).1 hp
  have hq : IsNConnective (n.map (fun k : ℕ ↦ (k : WithTop ℕ)))
      (spacesEdgeOfHom (singularKan.map q)) :=
    (isNConnective_spacesEdgeOfHom_iff_of_weakEquivalences (singularKan.map i)
      (singularKan.map (𝟙 _)) (by rw [← Functor.map_comp, ← Functor.map_comp, hiq,
        Category.comp_id]) hi' hid _).1 hf
  have : HomotopicalAlgebra.Fibration (singularKan.map q).hom := fibration_singular_mappingPathEnd f
  have hlift := (isNConnective_spacesEdgeOfHom_iff (singularKan.map q) _).1 hq
  -- Lift the CW complex to the fibration.
  have hK : HasLiftingProperty (initial.to K) q := by
    refine hasLiftingProperty_of_cells c hc q fun j hj ↦ ?_
    have h := hlift j (by
      induction n with
      | bot => exact absurd hj (by simp)
      | coe n => exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (WithBot.coe_le_coe.1 hj)))
    have := (sSetTopAdj.hasLiftingProperty_iff (SSet.boundary.{u} j).ι q).2 h
    exact HasLiftingProperty.of_arrow_iso_left (RealizedSimplex.boundaryArrowIso j) q
  have sq : CommSq (initial.to _) (initial.to K) q r := ⟨initialIsInitial.hom_ext _ _⟩
  let l : K ⟶ mappingPathSpace f := sq.lift
  have hl : l ≫ q = r := sq.fac_right
  -- Assemble the section in the homotopy category of spaces.
  have hiso := isIso_homMk_spacesEdgeOfHom_of_weakEquivalence _ hi'
  have hX := isIso_homMk_unitKan X
  have hY := isIso_homMk_unitKan Y
  let m {A B : TopCat.{u}} (g : A ⟶ B) := homMk (spacesEdgeOfHom (singularKan.map g))
  have hm {A B C : TopCat.{u}} (g : A ⟶ B) (g' : B ⟶ C) : m (g ≫ g') = m g ≫ m g' := by
    simp only [m]
    rw [Functor.map_comp, homMk_spacesEdgeOfHom_comp]
  have hsr : homMk (spacesEdgeOfHom (unitKan X)) ≫ m (s ≫ r) =
      homMk (spacesEdgeOfHom (unitKan X)) := by
    rw [← homMk_spacesEdgeOfHom_comp]
    have h := (homotopic_iff_singularAdjoint (s ≫ r) (𝟙 _)).1 ⟨H⟩
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_id] at h
    exact homMk_spacesEdgeOfHom_eq_of_homotopy h.some
  have hp' : homMk (spacesEdgeOfHom p) ≫ homMk (spacesEdgeOfHom (unitKan X)) =
      homMk (spacesEdgeOfHom (unitKan Y)) ≫ m f := by
    rw [← homMk_spacesEdgeOfHom_comp, unitKan_naturality, homMk_spacesEdgeOfHom_comp]
  refine ⟨homMk (spacesEdgeOfHom (unitKan X)) ≫ m s ≫ m l ≫ inv (m i) ≫
    inv (homMk (spacesEdgeOfHom (unitKan Y))), ?_⟩
  rw [← cancel_mono (homMk (spacesEdgeOfHom (unitKan X))), Category.assoc, hp', Category.id_comp]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  have hf' : m f = m i ≫ m q := (congrArg m hiq).symm.trans (hm i q)
  rw [hf', IsIso.inv_hom_id_assoc, ← hm, ← hm, hl, hsr]

/-- **[HTT Example 7.2.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=736).** Let `X` be a
Kan complex and `n ≥ -1`. The slice of the ∞-category of spaces over `X` has homotopy dimension at
most `n` exactly when `|X|` is a retract, in the homotopy category of spaces, of a CW complex of
dimension at most `n`. -/
theorem hasHomotopyDimensionLE_slice_spaces_iff (X : KanCat.{u}) (n : WithBot ℕ) :
    HasHomotopyDimensionLE
        (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        (overcategoryVertex (Edge.id (spaces.ofKan X))) n ↔
      IsHomotopyRetractOfCWComplex (toTop.obj X.obj) n := by
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op :=
    small_simplexCategoryNerve_op
  rw [hasHomotopyDimensionLE_slice_iff_forall_section exists_isInfinityColimit_spaces]
  refine ⟨isHomotopyRetractOfCWComplex_of_forall_section X n, fun h y p hp ↦ ?_⟩
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  obtain ⟨p', rfl⟩ : ∃ p' : Y ⟶ X, p = spacesEdgeOfHom p' := ⟨_, (spacesEdgeOfHom_spacesHom p).symm⟩
  exact exists_section_of_isHomotopyRetractOfCWComplex n h p' hp

/-! ### Consequences and boundary cases -/

/-- A CW complex of dimension at most `n`, and every space homotopy equivalent to it, satisfies
condition (2) of HTT Example 7.2.1.4. -/
theorem IsHomotopyRetractOfCWComplex.of_homotopyEquiv {K Z : TopCat.{u}} (c : TopCat.CWComplex K)
    {n : WithBot ℕ} (hc : ∀ e : c.Cells, ((e.j : ℕ) : WithBot ℕ) ≤ n)
    (e : ContinuousMap.HomotopyEquiv Z K) : IsHomotopyRetractOfCWComplex Z n :=
  ⟨K, c, hc, TopCat.ofHom e.toFun, TopCat.ofHom e.invFun, e.left_inv⟩

/-- Condition (2) of HTT Example 7.2.1.4 is invariant under homotopy equivalence. -/
theorem IsHomotopyRetractOfCWComplex.congr {Z Z' : TopCat.{u}} {n : WithBot ℕ}
    (h : IsHomotopyRetractOfCWComplex Z n) (e : ContinuousMap.HomotopyEquiv Z Z') :
    IsHomotopyRetractOfCWComplex Z' n := by
  obtain ⟨K, c, hc, s, r, H⟩ := h
  refine ⟨K, c, hc, TopCat.ofHom e.invFun ≫ s, r ≫ TopCat.ofHom e.toFun, ?_⟩
  exact (((ContinuousMap.Homotopic.refl e.toFun).comp H).comp (.refl e.invFun)).trans e.right_inv

/-- If `|X|` is homotopy equivalent to a CW complex of dimension at most `n`, then the slice of
spaces over `X` has homotopy dimension at most `n`. -/
theorem hasHomotopyDimensionLE_slice_spaces_of_homotopyEquiv (X : KanCat.{u}) {K : TopCat.{u}}
    (c : TopCat.CWComplex K) {n : WithBot ℕ} (hc : ∀ e : c.Cells, ((e.j : ℕ) : WithBot ℕ) ≤ n)
    (e : ContinuousMap.HomotopyEquiv (toTop.obj X.obj) K) :
    HasHomotopyDimensionLE
      (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      (overcategoryVertex (Edge.id (spaces.ofKan X))) n :=
  (hasHomotopyDimensionLE_slice_spaces_iff X n).2 (.of_homotopyEquiv c hc e)

/-- Let `A` be a simplicial set of dimension at most `n`. The slice of spaces over the singular
complex of `|A|` has homotopy dimension at most `n`. -/
theorem hasHomotopyDimensionLE_slice_spaces_singularKan_toTop (A : SSet.{u}) (n : ℕ)
    [A.HasDimensionLE n] :
    HasHomotopyDimensionLE
      (simplicialOvercategory (SSet.const (spaces.ofKan (singularKan.obj (toTop.obj A))) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      (overcategoryVertex (Edge.id (spaces.ofKan (singularKan.obj (toTop.obj A))))) n := by
  refine hasHomotopyDimensionLE_slice_spaces_of_homotopyEquiv _ (realizationCW A) (fun e ↦ ?_)
    (realizedSingularCounitHomotopyEquiv A)
  let s := realizationCWCellsEquiv _ e
  have h : s.dim = e.j := realizationCWCellsEquiv_dim _ e
  have hs := A.dim_lt_of_nonDegenerate ⟨_, s.nonDegenerate⟩ (n + 1)
  exact WithBot.coe_le_coe.2 (h ▸ Nat.lt_succ_iff.1 hs)

private theorem isEmpty_of_cells_bot {K : TopCat.{u}} (c : TopCat.CWComplex K)
    (hc : ∀ e : c.Cells, ((e.j : ℕ) : WithBot ℕ) ≤ ⊥) : IsEmpty K := by
  let q : TopCat.of PEmpty.{u + 1} ⟶ K := TopCat.ofHom ⟨PEmpty.elim, by fun_prop⟩
  have := hasLiftingProperty_of_cells c hc q fun j hj ↦ (WithBot.not_coe_le_bot j hj).elim
  have sq : CommSq (initial.to (TopCat.of PEmpty.{u + 1})) (initial.to K) q (𝟙 K) :=
    ⟨initial.hom_ext _ _⟩
  exact ⟨fun x ↦ (sq.lift x : PEmpty.{u + 1}).elim⟩

/-- **The case `n = -1`.** The slice of spaces over `X` has homotopy dimension at most `-1` exactly
when `X` is empty. -/
theorem hasHomotopyDimensionLE_slice_spaces_bot_iff (X : KanCat.{u}) :
    HasHomotopyDimensionLE
        (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        (overcategoryVertex (Edge.id (spaces.ofKan X))) ⊥ ↔ IsEmpty (X.obj _⦋0⦌) := by
  rw [hasHomotopyDimensionLE_slice_spaces_iff]
  constructor
  · rintro ⟨K, c, hc, s, -, -⟩
    have := isEmpty_of_cells_bot c hc
    exact ⟨fun x ↦ this.false (s (sSetTopAdj.unit.app X.obj |>.app _ x |> TopCat.toSSetObj₀Equiv))⟩
  · intro h
    refine .of_homotopyEquiv (realizationCW X.obj) (fun e ↦ ?_) (.refl _)
    exact (h.false (X.obj.map (⦋0⦌.const ⦋_⦌ 0).op (realizationCWCellsEquiv _ e).simplex)).elim

/-- **The case `n = 0`.** A path connected space which is a retract, up to homotopy, of a CW complex
of dimension at most `0` is contractible. -/
theorem IsHomotopyRetractOfCWComplex.contractibleSpace {Z : TopCat.{u}} [PathConnectedSpace Z]
    (h : IsHomotopyRetractOfCWComplex Z 0) : ContractibleSpace Z := by
  obtain ⟨K, c, hc, s, r, H⟩ := h
  -- The identity of `K` factors through the discrete space on the points of `K`.
  let D : TopCat.{u} := TopCat.discrete.obj K
  let v : D → K := fun x ↦ x
  let v' : K → D := fun x ↦ x
  let q : D ⟶ K := TopCat.ofHom (X := D) (Y := K) ⟨v, continuous_of_discreteTopology⟩
  have := hasLiftingProperty_of_cells c hc q fun j hj ↦ by
    obtain rfl : j = 0 := Nat.le_zero.1 (WithBot.coe_le_coe.1 hj)
    have h₁ : IsEmpty (TopCat.diskBoundary.{u} 0) :=
      ⟨fun x ↦ by simpa [Subsingleton.elim x.down.1 0] using x.down.2⟩
    have h₂ : Subsingleton (TopCat.disk.{u} 0) :=
      ⟨fun x y ↦ ULift.down_injective (Subtype.ext (Subsingleton.elim _ _))⟩
    refine ⟨fun {f g} _ ↦ ?_⟩
    let l : TopCat.disk.{u} 0 ⟶ D := TopCat.ofHom (X := TopCat.disk.{u} 0) (Y := D)
      ⟨fun x ↦ v' (g x), continuous_of_const fun x y ↦
        congrArg (fun z ↦ v' (g z)) (Subsingleton.elim x y)⟩
    have hl₁ : TopCat.diskBoundaryInclusion.{u} 0 ≫ l = f :=
      ConcreteCategory.hom_ext _ _ fun x ↦ h₁.elim x
    have hl₂ : l ≫ q = g := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    exact ⟨⟨⟨l, hl₁, hl₂⟩⟩⟩
  have sq : CommSq (initial.to D) (initial.to K) q (𝟙 K) :=
    ⟨initial.hom_ext _ _⟩
  let l : K ⟶ D := sq.lift
  have hl : l ≫ q = 𝟙 K := sq.fac_right
  -- The map from the connected space `Z` to the discrete space is constant.
  obtain ⟨z⟩ : Nonempty Z := inferInstance
  have hconst (x : Z) : (s ≫ l) x = (s ≫ l) z :=
    Continuous.isConst_of_preconnectedSpace (s ≫ l).hom.continuous x z
  suffices hr : (s ≫ r).hom = ContinuousMap.const Z (r (s z)) from
    (contractible_iff_id_nullhomotopic Z).2 ⟨r (s z), hr ▸ H.symm⟩
  ext x
  have hq (y : K) : q (l y) = y := ConcreteCategory.congr_hom hl y
  change r (s x) = r (s z)
  rw [← hq (s x), ← hq (s z)]
  exact congrArg (fun y ↦ r (q y)) (hconst x)

end

end HigherToposTheory
