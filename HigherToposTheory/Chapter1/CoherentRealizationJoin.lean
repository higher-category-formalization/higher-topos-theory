module

public import HigherToposTheory.Chapter1.CoherentRealization
public import HigherToposTheory.Chapter1.NerveJoin
public import LeanFormalizations.Quasicategories.EnrichedJoinFull
import LeanFormalizations.Quasicategories.SimplicialEnrichedCollageProduct
import Mathlib.CategoryTheory.Subterminal

/-!
# Coherent realization of a join

HTT §1.2.8, p. 41. The two inclusions exhibit full simplicial subcategories
of the realization of a join. There are no arrows from the second to the
first. The resulting comparison to the join of the realizations is unique
and natural in both simplicial sets.

The proof transfers uniqueness of mixed simplices across the realization
adjunction. Extending into the join of two copies of the source allows
the shared enriched comparison criterion to recover the pure homs.

The join of the edge with a point witnesses failure of strict commutation.
The equivalence of simplicial categories in Corollary 4.2.1.4 is a separate
assertion.
-/

public section

open CategoryTheory EnrichedCategory Limits
open LeanFormalizations.Quasicategories
  (EnrichedJoin UniqueMixedSimplices uniqueMixedSimplices_simplicialNerve)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- The inclusion of the first simplicial category in the enriched join. -/
abbrev simplicialCategoryJoinInl (C D : SmallSimplicialCategory.{u}) :
    C ⟶ simplicialCategoryJoin C D :=
  EnrichedJoin.inclLeft SSet.{u} C D

/-- The inclusion of the second simplicial category in the enriched join. -/
abbrev simplicialCategoryJoinInr (C D : SmallSimplicialCategory.{u}) :
    D ⟶ simplicialCategoryJoin C D :=
  EnrichedJoin.inclRight SSet.{u} C D

/-- The enriched join as a functor in both variables. -/
abbrev simplicialCategoryJoinBifunctor :
    SmallSimplicialCategory.{u} × SmallSimplicialCategory.{u} ⥤
      SmallSimplicialCategory.{u} where
  obj X := simplicialCategoryJoin X.1 X.2
  map f := EnrichedJoin.mapPair SSet.{u} f.1 f.2
  map_id X := EnrichedJoin.mapPair_id SSet.{u} X.1 X.2
  map_comp f g := EnrichedJoin.mapPair_comp SSet.{u} f.1 f.2 g.1 g.2

variable (X Y : SSet.{u})

/-- Terminal homs from the first image to the second give a unique extension
from the realization of the join. We only need the hom condition on the images. -/
theorem existsUnique_coherentRealizationJoinExtension (D : SmallSimplicialCategory.{u})
    (i : coherentRealization.obj X ⟶ D) (j : coherentRealization.obj Y ⟶ D)
    (forward : ∀ x y, IsTerminal (i.obj x ⟶[SSet.{u}] j.obj y)) :
    ∃! F : coherentRealization.obj (simplicialJoin X Y) ⟶ D,
      coherentRealization.map (simplicialJoinInl X Y) ≫ F = i ∧
      coherentRealization.map (simplicialJoinInr X Y) ≫ F = j := by
  let adj := coherentRealizationAdjunction.{u}
  have mix : UniqueMixedSimplices ((adj.homEquiv X D) i) ((adj.homEquiv Y D) j) := by
    have h : UniqueMixedSimplices
        (simplicialNerveFunctor.map i) (simplicialNerveFunctor.map j) :=
      uniqueMixedSimplices_simplicialNerve
        (C := ForgetEnrichment SSet.{u} (coherentRealization.obj X))
        (D := ForgetEnrichment SSet.{u} (coherentRealization.obj Y))
        (E := ForgetEnrichment SSet.{u} D) i j forward
    intro p q x y
    simpa only [Adjunction.homEquiv_apply, Category.assoc] using
      h (x ≫ adj.unit.app X) (y ≫ adj.unit.app Y)
  have hs : ∃! f : simplicialJoin X Y ⟶ simplicialNerveFunctor.obj D,
      simplicialJoinInl X Y ≫ f = (adj.homEquiv X D) i ∧
      simplicialJoinInr X Y ≫ f = (adj.homEquiv Y D) j := mix.existsUnique
  obtain ⟨f, ⟨hl, hr⟩, hu⟩ := hs
  refine ⟨(adj.homEquiv _ D).symm f, ⟨?_, ?_⟩, ?_⟩
  · rw [← adj.homEquiv_naturality_left_symm, hl, Equiv.symm_apply_apply]
  · rw [← adj.homEquiv_naturality_left_symm, hr, Equiv.symm_apply_apply]
  rintro g ⟨gl, gr⟩
  apply (adj.homEquiv _ D).injective
  rw [Equiv.apply_symm_apply]
  apply hu
  constructor
  · rw [← adj.homEquiv_naturality_left, gl]
  · rw [← adj.homEquiv_naturality_left, gr]

/-- The comparison of HTT §1.2.8 is the unique functor compatible with both
inclusions of the two realized simplicial sets. -/
theorem existsUnique_coherentRealizationJoinComparison :
    ∃! F : coherentRealization.obj (simplicialJoin X Y) ⟶
        simplicialCategoryJoin (coherentRealization.obj X) (coherentRealization.obj Y),
      coherentRealization.map (simplicialJoinInl X Y) ≫ F = simplicialCategoryJoinInl _ _ ∧
      coherentRealization.map (simplicialJoinInr X Y) ≫ F = simplicialCategoryJoinInr _ _ :=
  existsUnique_coherentRealizationJoinExtension X Y _ _ _
    (EnrichedJoin.simplicialPresentation.{u} _ _).forward

/-- The canonical map from the realization of a join to the join of the
realizations (HTT §1.2.8, p. 41). -/
def coherentRealizationJoinComparison :
    coherentRealization.obj (simplicialJoin X Y) ⟶
      simplicialCategoryJoin (coherentRealization.obj X) (coherentRealization.obj Y) :=
  (existsUnique_coherentRealizationJoinComparison X Y).choose

/-- The restriction to the first block is its canonical inclusion. -/
theorem coherentRealizationJoinComparison_inl :
    coherentRealization.map (simplicialJoinInl X Y) ≫ coherentRealizationJoinComparison X Y =
      simplicialCategoryJoinInl _ _ :=
  (existsUnique_coherentRealizationJoinComparison X Y).choose_spec.1.1

/-- The restriction to the second block is its canonical inclusion. -/
theorem coherentRealizationJoinComparison_inr :
    coherentRealization.map (simplicialJoinInr X Y) ≫ coherentRealizationJoinComparison X Y =
      simplicialCategoryJoinInr _ _ :=
  (existsUnique_coherentRealizationJoinComparison X Y).choose_spec.1.2

/-- The comparison labels every object in the left image by its source. -/
theorem coherentRealizationJoinComparison_obj_inl (a : coherentRealization.obj X) :
    (coherentRealizationJoinComparison X Y).obj
      ((coherentRealization.map (simplicialJoinInl X Y)).obj a) = EnrichedJoin.left a :=
  EnrichedJoin.comparison_obj_left _ _ (coherentRealizationJoinComparison_inl X Y) a

/-- The comparison labels every object in the right image by its source. -/
theorem coherentRealizationJoinComparison_obj_inr (b : coherentRealization.obj Y) :
    (coherentRealizationJoinComparison X Y).obj
      ((coherentRealization.map (simplicialJoinInr X Y)).obj b) = EnrichedJoin.right b :=
  EnrichedJoin.comparison_obj_right _ _ (coherentRealizationJoinComparison_inr X Y) b

/-- There are no arrows from the right block to the left block, in any degree. -/
def coherentRealizationJoinBackward (b : coherentRealization.obj Y) (a : coherentRealization.obj X) :
    IsInitial ((coherentRealization.map (simplicialJoinInr X Y)).obj b ⟶[SSet.{u}]
      (coherentRealization.map (simplicialJoinInl X Y)).obj a) :=
  EnrichedJoin.isInitial_of_comparison _ _ _ (coherentRealizationJoinComparison_inl X Y)
    (coherentRealizationJoinComparison_inr X Y) b a

/-- The two blocks extend uniquely into the join of two copies of the
realization. This is the input for the enriched full-block criterion. -/
theorem existsUnique_coherentRealizationJoinDouble :
    let E := coherentRealization.obj (simplicialJoin X Y)
    let i := coherentRealization.map (simplicialJoinInl X Y)
    let j := coherentRealization.map (simplicialJoinInr X Y)
    ∃! F : E ⟶ simplicialCategoryJoin E E,
      i ≫ F = i ≫ simplicialCategoryJoinInl E E ∧ j ≫ F = j ≫ simplicialCategoryJoinInr E E := by
  intro E i j
  exact existsUnique_coherentRealizationJoinExtension X Y (simplicialCategoryJoin E E)
    (i ≫ simplicialCategoryJoinInl E E) (j ≫ simplicialCategoryJoinInr E E)
    (fun x y ↦ (EnrichedJoin.simplicialPresentation.{u} E E).forward (i.obj x) (j.obj y))

/-- The two inclusions exhibit the objects of the realization of the join
as the disjoint sum of the objects of the two realizations. -/
@[expose] def coherentRealizationJoinObjectEquiv :
    (coherentRealization.obj X : Type u) ⊕ (coherentRealization.obj Y : Type u) ≃
      (coherentRealization.obj (simplicialJoin X Y) : Type u) :=
  EnrichedJoin.objectEquivOfComparison _ _ _ (coherentRealizationJoinComparison_inl X Y)
    (coherentRealizationJoinComparison_inr X Y) (existsUnique_coherentRealizationJoinDouble X Y)

/-- The left summand is included by realization of the left inclusion. -/
theorem coherentRealizationJoinObjectEquiv_inl (a : coherentRealization.obj X) :
    coherentRealizationJoinObjectEquiv X Y (.inl a) =
      (coherentRealization.map (simplicialJoinInl X Y)).obj a := rfl

/-- The right summand is included by realization of the right inclusion. -/
theorem coherentRealizationJoinObjectEquiv_inr (b : coherentRealization.obj Y) :
    coherentRealizationJoinObjectEquiv X Y (.inr b) =
      (coherentRealization.map (simplicialJoinInr X Y)).obj b := rfl

/-- The inverse reads the object label of the comparison. -/
theorem coherentRealizationJoinObjectEquiv_symm (x : coherentRealization.obj (simplicialJoin X Y)) :
    (coherentRealizationJoinObjectEquiv X Y).symm x =
      match (coherentRealizationJoinComparison X Y).obj x with
      | .left a => .inl a
      | .right b => .inr b := by
  simp only [coherentRealizationJoinObjectEquiv, EnrichedJoin.objectEquivOfComparison,
    Equiv.coe_fn_symm_mk]
  cases (coherentRealizationJoinComparison X Y).obj x <;> rfl

/-- Both inclusions give full simplicial subcategories. These are isomorphisms
of the actual hom simplicial sets. -/
theorem coherentRealizationJoinFull :
    (∀ a a', IsIso ((coherentRealization.map (simplicialJoinInl X Y)).map a a')) ∧
    (∀ b b', IsIso ((coherentRealization.map (simplicialJoinInr X Y)).map b b')) :=
  EnrichedJoin.fullOfComparison _ _ _ (coherentRealizationJoinComparison_inl X Y)
    (coherentRealizationJoinComparison_inr X Y) (existsUnique_coherentRealizationJoinDouble X Y)

/-- Naturality of the comparison for arbitrary maps of both simplicial sets. -/
theorem coherentRealizationJoinComparison_naturality {X Y X' Y' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    coherentRealization.map (simplicialJoinBifunctor.map (f ×ₘ g)) ≫
        coherentRealizationJoinComparison X' Y' =
      coherentRealizationJoinComparison X Y ≫
        simplicialCategoryJoinBifunctor.map (coherentRealization.map f ×ₘ coherentRealization.map g) := by
  let C := coherentRealization.obj X'
  let D := coherentRealization.obj Y'
  let F := coherentRealization.map f
  let G := coherentRealization.map g
  have h := existsUnique_coherentRealizationJoinExtension X Y (simplicialCategoryJoin C D)
    (F ≫ simplicialCategoryJoinInl C D) (G ≫ simplicialCategoryJoinInr C D)
    (fun a b ↦ (EnrichedJoin.simplicialPresentation.{u} C D).forward (F.obj a) (G.obj b))
  apply h.unique
  · constructor
    · rw [← Category.assoc, ← Functor.map_comp, simplicialJoinInl_naturality, Functor.map_comp,
        Category.assoc, coherentRealizationJoinComparison_inl]
    · rw [← Category.assoc, ← Functor.map_comp, simplicialJoinInr_naturality, Functor.map_comp,
        Category.assoc, coherentRealizationJoinComparison_inr]
  · constructor
    · rw [← Category.assoc, coherentRealizationJoinComparison_inl]
      exact EnrichedJoin.inclLeft_comp_mapPair SSet.{u} F G
    · rw [← Category.assoc, coherentRealizationJoinComparison_inr]
      exact EnrichedJoin.inclRight_comp_mapPair SSet.{u} F G

-- The obstruction to strict commutation is already visible on the edge
-- joined to a point. Subterminality of every hom survives isomorphism.
private def homsSubterminal (C : SmallSimplicialCategory.{u}) : Prop :=
  ∀ x y : C, IsSubterminal (x ⟶[SSet.{u}] y)

private theorem homsSubterminal_of_iso {C D : SmallSimplicialCategory.{u}}
    (e : C ≅ D) (h : homsSubterminal D) : homsSubterminal C := by
  intro x y Z f g
  have hcomp : Mono ((e.hom ≫ e.inv).map x y) := by
    rw [e.hom_inv_id]
    exact inferInstanceAs (Mono (𝟙 (x ⟶[SSet.{u}] y)))
  change Mono (e.hom.map x y ≫ e.inv.map (e.hom.obj x) (e.hom.obj y)) at hcomp
  have : Mono (e.hom.map x y) := mono_of_mono _ (e.inv.map (e.hom.obj x) (e.hom.obj y))
  exact (cancel_mono (e.hom.map x y)).mp (h _ _ _ _)

private theorem homsSubterminal_join {C D : SmallSimplicialCategory.{u}}
    (hc : homsSubterminal C) (hd : homsSubterminal D) :
    homsSubterminal (simplicialCategoryJoin C D) := by
  rintro (a | a) (b | b)
  · exact hc a b
  · intro Z f g
    exact ((EnrichedJoin.simplicialPresentation.{u} C D).forward a b).hom_ext f g
  · intro Z f g
    exact (IsInitial.ofStrict f
      ((EnrichedJoin.simplicialPresentation.{u} C D).backward a b)).hom_ext f g
  · exact hd a b

private theorem homsSubterminal_edge :
    homsSubterminal (coherentRealization.obj (Δ[1] : SSet.{u})) := by
  apply homsSubterminal_of_iso (coherentRealizationStdSimplexIso.app ⦋1⦌)
  intro x y Z f g
  exact LeanFormalizations.Quasicategories.SimplicialEnrichedCollage.interval_hom_ext
    (i := x) (j := y) f g

private theorem homsSubterminal_point :
    homsSubterminal (coherentRealization.obj (Δ[0] : SSet.{u})) := by
  apply homsSubterminal_of_iso (coherentRealizationStdSimplexIso.app ⦋0⦌)
  intro x y Z f g
  change SimplicialThickening (ULift.{u} (Fin 1)) at x y
  have : Subsingleton (SimplicialThickening.Path x.as y.as) := by
    rw [Subsingleton.elim y.as x.as]
    infer_instance
  exact SimplicialThickening.hom_ext_of_subsingleton (i := x) (j := y) f g

private theorem not_homsSubterminal_triangle :
    ¬ homsSubterminal (cosimplicialThickening.{u}.obj ⦋2⦌) := by
  intro h
  let i : ULift.{u} (Fin 3) := ⟨0⟩
  let k : ULift.{u} (Fin 3) := ⟨1⟩
  let j : ULift.{u} (Fin 3) := ⟨2⟩
  let x : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨i⟩
  let y : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨j⟩
  have hij : i ≤ j := by decide
  let direct := thickeningEndpointPath i j hij
  let via := SimplicialThickening.Path.Icc hij
  let f : (x ⟶[SSet.{u}] y) _⦋0⦌ := CategoryTheory.nerveEquiv.symm direct
  let g : (x ⟶[SSet.{u}] y) _⦋0⦌ := CategoryTheory.nerveEquiv.symm via
  have eq : f = g := SSet.yonedaEquiv.symm.injective
    (h x y (SSet.yonedaEquiv.symm f) (SSet.yonedaEquiv.symm g))
  have paths : direct = via := CategoryTheory.nerveEquiv.symm.injective eq
  have hk : k ∈ direct.I := by
    rw [paths]
    change k ∈ (SimplicialThickening.Path.Icc hij).I
    rw [SimplicialThickening.Path.Icc_I, Set.mem_Icc]
    decide
  simp [direct, thickeningEndpointPath, k, i, j] at hk

/-- Coherent realization does not commute with joins, even up to isomorphism
of simplicial categories. For the edge joined to a point, the source has two
distinct paths from 0 to 2. Every hom of the target is subterminal. -/
theorem coherentRealizationJoin_not_nonempty_iso :
    ¬ Nonempty (coherentRealization.obj (simplicialJoin (Δ[1] : SSet.{u}) Δ[0]) ≅
      simplicialCategoryJoin (coherentRealization.obj Δ[1]) (coherentRealization.obj Δ[0])) := by
  rintro ⟨e⟩
  apply not_homsSubterminal_triangle.{u}
  exact homsSubterminal_of_iso
    ((coherentRealizationStdSimplexIso.app ⦋2⦌).symm ≪≫
      (coherentRealization.mapIso (simplicialJoinStdIso 1 0)).symm ≪≫ e)
    (homsSubterminal_join homsSubterminal_edge homsSubterminal_point)

/-- In particular, the canonical comparison for the edge and the point
is not an isomorphism. -/
theorem coherentRealizationJoinComparison_not_isIso :
    ¬ IsIso (coherentRealizationJoinComparison (Δ[1] : SSet.{u}) Δ[0]) := by
  intro h
  exact coherentRealizationJoin_not_nonempty_iso.{u}
    ⟨asIso (coherentRealizationJoinComparison (Δ[1] : SSet.{u}) Δ[0])⟩

end

end HigherToposTheory
