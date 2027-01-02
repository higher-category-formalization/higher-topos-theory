module

public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
public import HigherToposTheory.Chapter3.CartesianMappingSimplexComparison
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter3.CartesianCylinderEndpoint
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Marked comparison of a Cartesian mapping simplex

[HTT Proposition 3.2.2.14, printed p. 187](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=205).
The marked mapping spaces agree with the full subcategories of the ordinary
function simplicial sets on maps over the base preserving the markings.
A Cartesian edge in the target can be compared with the image of the marked
transition at an equivalent vertex in its actual target fiber.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {n : ℕ} {X Y : SSet.{u}} {D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}}
  {p : X ⟶ Δ[n]} {q : cartesianMappingSimplex D ⟶ X}

/-- The original marked mapping simplex as an object over its actual standard simplex. -/
abbrev markedCartesianMappingSimplexOver (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    MarkedSSetOver (Δ[n] : SSet.{u}) :=
  MarkedSSetOver.mk (markedCartesianMappingSimplex D) (cartesianMappingSimplexProjection D)

/-- The printed quasi-equivalence itself, equipped with its map of marked objects over the base. -/
@[expose]
def markedCartesianMappingSimplexComparison
    (h : IsCartesianMappingSimplexQuasiEquivalence D p q) :
    markedCartesianMappingSimplexOver D ⟶
      MarkedSSetOver.mk (MarkedSSet.natural p ((isCartesianFibration_iff_shared p).2 h.cartesian)) p :=
  Over.homMk
    { hom := q
      map_mem := fun he ↦ (MarkedSSet.mem_natural_marked_iff ((isCartesianFibration_iff_shared p).2 h.cartesian) _).2 (h.carriesMarked _ he) }
    (MarkedSSet.hom_ext h.overBase)

@[simp]
theorem markedCartesianMappingSimplexComparison_left_hom
    (h : IsCartesianMappingSimplexQuasiEquivalence D p q) :
    (markedCartesianMappingSimplexComparison h).left.hom = q :=
  by unfold markedCartesianMappingSimplexComparison; rfl

private theorem stdSimplex_vertex_eq_of_homotopyIso {m : ℕ}
    {x y : (Δ[m] : SSet.{u}) _⦋0⦌}
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) : x = y := by
  let e := stdSimplex.isoNerve.{u} m
  let a := (mapHomotopyCategory e.hom).mapIso i
  let F : (nerve (ULift.{u} (Fin (m + 1)))).HomotopyCategory ⥤ ULift.{u} (Fin (m + 1)) :=
    SSet.Truncated.HomotopyCategory.descOfTruncation (𝟙 _)
  let b := F.mapIso a
  have h := le_antisymm (leOfHom b.hom) (leOfHom b.inv)
  exact (ConcreteCategory.bijective_of_isIso (e.hom.app (op ⦋0⦌))).1 (nerveEquiv.injective h)

private theorem uncurry_functionSpaceVertex {A B : SSet.{u}} (f : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) = fst _ _ ≫ f := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using uncurry_functionSpaceDiagramPoint f Δ[0]

private theorem eval_functionSpaceVertex {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (evalAtVertex x B).app (op ⦋0⦌) (functionSpaceVertexEquiv A B f) = f.app (op ⦋0⦌) x := by
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (functionSpaceVertexEquiv A B f),
    ← SSet.yonedaEquiv_comp, comp_evalAtVertex, uncurry_functionSpaceVertex,
    lift_fst_assoc, SSet.const_comp, SSet.yonedaEquiv_const]

private theorem stdSimplex_hom_eq_of_homotopyIso {A : SSet.{u}} {g g' : A ⟶ (Δ[n] : SSet.{u})}
    (i : HomotopyCategory.mk (functionSpaceVertexEquiv A _ g) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv A _ g')) : g = g' := by
  apply stdSimplex_hom_ext_on_vertices
  intro x
  have h := stdSimplex_vertex_eq_of_homotopyIso ((mapHomotopyCategory (evalAtVertex x _)).mapIso i)
  change (evalAtVertex x _).app (op ⦋0⦌) (functionSpaceVertexEquiv A _ g) =
    (evalAtVertex x _).app (op ⦋0⦌) (functionSpaceVertexEquiv A _ g') at h
  simpa only [eval_functionSpaceVertex] using h

/-- A categorical equivalence detects the exact map to an ordinal simplex. -/
private theorem stdSimplex_hom_ext_of_categoricalEquivalence {A B : SSet.{u}}
    (a : A ⟶ B) (ha : categoricalEquivalences a)
    {g g' : B ⟶ (Δ[n] : SSet.{u})} (he : a ≫ g = a ≫ g') : g = g' := by
  let : (Δ[n] : SSet.{u}).Quasicategory := quasicategory_stdSimplex n
  have hc : SSet.functionSpaceIsoClass g = SSet.functionSpaceIsoClass g' := by
    apply (ha Δ[n]).injective
    simpa only [SSet.pre_functionSpaceIsoClass] using congrArg SSet.functionSpaceIsoClass he
  obtain ⟨i⟩ := Quotient.exact hc
  exact stdSimplex_hom_eq_of_homotopyIso i

/-- The constant fiber coordinate gives a marked edge over any base edge ending at its label. -/
private theorem exists_marked_lift_at_fiber_vertex (b : (Δ[1] : SSet.{u}) ⟶ Δ[n])
    (x : (D.obj (op (mappingSimplexLastVertex (stdSimplex.objEquiv (SSet.yonedaEquiv b))))) _⦋0⦌) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex D,
      e ∈ cartesianMappingSimplexMarkedEdges D ∧
      e ≫ cartesianMappingSimplexProjection D = b ∧
      stdSimplex.δ (0 : Fin 2) ≫ e =
        SSet.yonedaEquiv.symm (((cartesianMappingSimplexVertexFiberIso D _).inv ≫
          pullback.fst (cartesianMappingSimplexProjection D) (cartesianMappingSimplexVertexMap _)).app
            (op ⦋0⦌) x) := by
  let a := stdSimplex.objEquiv (SSet.yonedaEquiv b)
  let i := mappingSimplexLastVertex a
  let e : (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex D :=
    SSet.yonedaEquiv.symm ⟨a, (D.obj (op i)).σ 0 x⟩
  refine ⟨e, (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm _ _ _).2
    (by simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range]; exact ⟨0, x, rfl⟩), ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv e = ⟨a, (D.obj (op i)).σ 0 x⟩ from
      Equiv.apply_symm_apply _ _]
    exact stdSimplex.objEquiv.symm_apply_apply _
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, cartesianMappingSimplexVertexFiberIso_inv_fst_app]
    rw [stdSimplex.yonedaEquiv_δ_comp, show SSet.yonedaEquiv e = ⟨a, (D.obj (op i)).σ 0 x⟩ from
      Equiv.apply_symm_apply _ _]
    change (⟨SimplexCategory.δ 0 ≫ a, _⟩ : (cartesianMappingSimplex D) _⦋0⦌) = _
    have hδ : SimplexCategory.δ (0 : Fin 2) ≫ a = SimplexCategory.const ⦋0⦌ ⦋n⦌ i := by
      ext j
      change Fin 1 at j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    refine Sigma.ext hδ (heq_of_eq ?_)
    change (D.map (cartesianMappingSimplexLastVertexMap (SimplexCategory.δ (0 : Fin 2)).op a)).app _
      ((D.obj (op i)).δ 0 ((D.obj (op i)).σ 0 x)) = x
    have hId : cartesianMappingSimplexLastVertexMap (SimplexCategory.δ (0 : Fin 2)).op a =
        𝟙 (op i) := Subsingleton.elim _ _
    rw [hId]
    change ((D.map (𝟙 (op i))).app (op ⦋0⦌))
      ((D.obj (op i)).δ 0 ((D.obj (op i)).σ 0 x)) = x
    rw [D.map_id]
    change (D.obj (op i)).δ 0 ((D.obj (op i)).σ 0 x) = x
    exact ConcreteCategory.congr_hom ((D.obj (op i)).δ_comp_σ_self' (n := 0) (i := 0) rfl) x

private theorem edge_target {Z : SSet.{u}} {x y : Z _⦋0⦌} (e : Edge x y) :
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm y := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, e.tgt_eq]

private theorem cartesian_of_equivalence {Z : SSet.{u}} {s : Z ⟶ (Δ[n] : SSet.{u})}
    (hs : IsCartesianFibration s) {x y : Z _⦋0⦌} (a : Edge x y)
    (ha : IsIso (HomotopyCategory.homMk a)) :
    IsCartesianEdge s (SSet.yonedaEquiv.symm a.edge) := by
  let : (Δ[n] : SSet.{u}).Quasicategory := quasicategory_stdSimplex n
  let : InnerFibration s := hs.innerFibration
  exact ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map s a).1 ha).1

private theorem map_equivalence {A B : SSet.{u}} (f : A ⟶ B) {x y : A _⦋0⦌} (e : Edge x y)
    (he : IsIso (HomotopyCategory.homMk e)) : IsIso (HomotopyCategory.homMk (e.map f)) := by
  rw [← mapHomotopyCategory_map_homMk]
  exact ((mapHomotopyCategory f).mapIso (@asIso _ _ _ _ _ he)).isIso_hom

/-- A vertical equivalence from the image of a literal marked transition relates its
Cartesian image to any Cartesian edge over the same base edge. -/
private theorem preserves_cartesian_of_marked_transition {r : Y ⟶ (Δ[n] : SSet.{u})}
    (hp : IsCartesianFibration p) (hr : IsCartesianFibration r)
    {f : X ⟶ Y} (hf : f ≫ r = p) {e e' : (Δ[1] : SSet.{u}) ⟶ X}
    (he : IsCartesianEdge p e) (he' : IsCartesianEdge p e') (he'f : IsCartesianEdge r (e' ≫ f))
    (hb : e' ≫ p = e ≫ p)
    (a : Edge (X.δ 0 (SSet.yonedaEquiv e')) (X.δ 0 (SSet.yonedaEquiv e)))
    (ha : IsIso (HomotopyCategory.homMk a)) : IsCartesianEdge r (e ≫ f) := by
  let : (Δ[n] : SSet.{u}).Quasicategory := quasicategory_stdSimplex n
  let : InnerFibration p := hp.innerFibration
  let : X.Quasicategory := quasicategory_of_innerFibration p
  let b := Edge.mk' (SSet.yonedaEquiv e')
  let c := Edge.compStruct b a
  let t : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm c.simplex
  let l := stdSimplex.δ (1 : Fin 3) ≫ t
  have hFirst : stdSimplex.δ (2 : Fin 3) ≫ t = e' := by
    rw [show t = SSet.yonedaEquiv.symm c.simplex from rfl, stdSimplex.δ_comp_yonedaEquiv_symm,
      c.d₂, show b.edge = SSet.yonedaEquiv e' from Edge.mk'_edge _, Equiv.symm_apply_apply]
  have hLast : stdSimplex.δ (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm a.edge := by
    rw [show t = SSet.yonedaEquiv.symm c.simplex from rfl, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀]
  have hlTarget : stdSimplex.δ (0 : Fin 2) ≫ l = stdSimplex.δ 0 ≫ e := by
    rw [show l = stdSimplex.δ (1 : Fin 3) ≫ t from rfl, ← Category.assoc,
      show stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) by decide,
      Category.assoc, hLast, edge_target, ← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
  have hlBase : l ≫ p = e ≫ p := by
    apply stdSimplex_hom_ext_on_vertices
    intro z
    have hz : z = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) ∨
        z = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) := by
      let i := stdSimplex.obj₀Equiv z
      have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      rcases hi i with hi | hi
      · right
        exact stdSimplex.obj₀Equiv.injective (hi.trans (by decide))
      · left
        exact stdSimplex.obj₀Equiv.injective (hi.trans (by decide))
    rcases hz with rfl | rfl
    · rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← Category.assoc,
        hlTarget, Category.assoc]
    · have hSource : stdSimplex.δ (1 : Fin 2) ≫ l = stdSimplex.δ 1 ≫ e' := by
        rw [show l = stdSimplex.δ (1 : Fin 3) ≫ t from rfl, ← Category.assoc,
          show stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) by decide,
          Category.assoc, hFirst]
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← Category.assoc,
        hSource, Category.assoc, hb]
  have hl : IsCartesianEdge p l :=
    (hp.isCartesianEdge_first_iff_long t (hLast.symm ▸ cartesian_of_equivalence hp a ha)).1
      (hFirst.symm ▸ he')
  have hLastF : IsCartesianEdge r (stdSimplex.δ 0 ≫ t ≫ f) := by
    rw [← Category.assoc, hLast, SSet.yonedaEquiv_symm_comp]
    exact cartesian_of_equivalence hr (a.map f) (map_equivalence f a ha)
  have hFirstF : IsCartesianEdge r (stdSimplex.δ 2 ≫ t ≫ f) := by
    rwa [← Category.assoc, hFirst]
  have hlF : IsCartesianEdge r (l ≫ f) := by
    simpa only [l, Category.assoc] using (hr.isCartesianEdge_first_iff_long (t ≫ f) hLastF).1 hFirstF
  obtain ⟨s, hsLast, hsLong, hsBase⟩ := exists_triangle_of_isCartesianEdge p hl hlTarget hlBase
  have hsFirst : IsCartesianEdge p (stdSimplex.δ 2 ≫ s) :=
    (hp.isCartesianEdge_first_iff_long s (hsLast.symm ▸ hl)).2 (hsLong.symm ▸ he)
  have hsFirstBase : (stdSimplex.δ 2 ≫ s) ≫ p = stdSimplex.σ 0 ≫ (stdSimplex.δ 1 ≫ e ≫ p) := by
    rw [Category.assoc, hsBase, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]
  have hsFirstF := hr.isCartesianEdge_comp_of_comp_eq_const
    (G := 𝟙 _) (by rwa [Category.comp_id]) hsFirst hsFirstBase
  have hFinal := (hr.isCartesianEdge_first_iff_long (s ≫ f)
    (by rwa [← Category.assoc, hsLast])).1 (by simpa only [Category.assoc] using hsFirstF)
  rwa [← Category.assoc, hsLong] at hFinal


private theorem fullSubcategory_homotopyIso {A : SSet.{u}} [A.Quasicategory]
    (P : ObjectProperty A.HomotopyCategory)
    {x y : (fullSubcategory A P : SSet.{u}) _⦋0⦌}
    (i : HomotopyCategory.mk x.val ≅ HomotopyCategory.mk y.val) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  refine ⟨ff.preimageIso ?_⟩
  simp only [SSet.mapHomotopyCategory_obj_mk]
  exact i

private theorem categoricalEquivalence_of_fullSubcategory_square
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (P : ObjectProperty A.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (f : A ⟶ B) (hf : categoricalEquivalences f)
    (g : (fullSubcategory A P : SSet.{u}) ⟶ (fullSubcategory B Q : SSet.{u}))
    (comm : g ≫ (fullSubcategory B Q).ι = (fullSubcategory A P).ι ≫ f)
    (reflect : ∀ x : A _⦋0⦌, Q (HomotopyCategory.mk (f.app (op ⦋0⦌) x)) →
      P (HomotopyCategory.mk x))
    (sat : ∀ {x y : B.HomotopyCategory}, (x ≅ y) → Q y → Q x) :
    categoricalEquivalences g := by
  let L := fullSubcategory A P
  let R := fullSubcategory B Q
  obtain ⟨ess, fullyFaithful⟩ := (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).1 hf
  refine (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse g).2 ⟨⟨?_⟩, ?_⟩
  · intro y
    let y' := HomotopyCategory.objEquiv y
    obtain ⟨x, ⟨e⟩⟩ := ess.mem_essImage (HomotopyCategory.mk y'.val)
    let x' := HomotopyCategory.objEquiv x
    let xL : (L : SSet.{u}) _⦋0⦌ := ⟨x',
      (mem_fullSubcategory_obj_zero P x').2
        (reflect x' (sat e ((mem_fullSubcategory_obj_zero Q y'.val).1 y'.property)))⟩
    have he : (g.app (op ⦋0⦌) xL).val = f.app (op ⦋0⦌) x' :=
      congrArg (fun k : (L : SSet.{u}) ⟶ B ↦ k.app (op ⦋0⦌) xL) comm
    obtain ⟨j⟩ := fullSubcategory_homotopyIso Q
      (x := g.app (op ⦋0⦌) xL) (y := y') (eqToIso (congrArg HomotopyCategory.mk he) ≪≫ e)
    exact ⟨HomotopyCategory.mk xL, ⟨j ≪≫ eqToIso (HomotopyCategory.objEquiv.symm_apply_apply y)⟩⟩
  · intro x y
    let fL := L.ι
    let fR := R.ι
    let _ := isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
    let _ := isIso_rightMappingSpaceMap_fullSubcategory_ι Q (g.app _ x) (g.app _ y)
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (fL.app _ x) (fL.app _ y)
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (g.app _ x) (g.app _ y)
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (f.app _ (fL.app _ x)) (f.app _ (fL.app _ y))
    have hF := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap f (fL.app _ x) (fL.app _ y))).2
        (fullyFaithful (fL.app _ x) (fL.app _ y))
    have hC : categoricalEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (fL ≫ f) x y) := by
      rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
      exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hF
    have hC' : categoricalEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (g ≫ fR) x y) := comm.symm ▸ hC
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at hC'
    exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
      (categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences.of_isIso _) hC')

namespace MarkedSSet

variable {S A B K : SSet.{u}}

/-- The underlying simplicial map has the exact structure map and preserves every marked edge. -/
@[expose]
def IsMapOver (U V : MarkedSSetOver S) (f : U.left.obj ⟶ V.left.obj) : Prop :=
  f ≫ V.hom.hom = U.hom.hom ∧ ∀ e ∈ U.left.marked, e ≫ f ∈ V.left.marked

private theorem slice_uncurry (g : K ⟶ (ihom A).obj B) (v : K _⦋0⦌) :
    lift (𝟙 A) (SSet.const v) ≫ uncurry g =
      (functionSpaceVertexEquiv A B).symm (g.app (op ⦋0⦌) v) := by
  let w : (Δ[0] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm v
  let s := lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)
  have hs : s ≫ A ◁ w = lift (𝟙 A) (SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [s]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
      simp [w, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [show lift (𝟙 A) (SSet.const v) = s ≫ A ◁ w from hs.symm, Category.assoc,
    ← uncurry_natural_left, show w ≫ g = SSet.yonedaEquiv.symm (g.app (op ⦋0⦌) v) by
      rw [SSet.yonedaEquiv_symm_comp]]
  rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv A B) (g.app (op ⦋0⦌) v),
    uncurry_functionSpaceVertex, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]

private theorem isMapOver_slices_iff (U V : MarkedSSetOver (Δ[n] : SSet.{u}))
    (F : U.left.obj ⊗ K ⟶ V.left.obj) :
    (∀ v : K _⦋0⦌, IsMapOver U V (lift (𝟙 _) (SSet.const v) ≫ F)) ↔
      (F ≫ V.hom.hom = fst _ _ ≫ U.hom.hom) ∧
        IsMarkedTensorHom U.left (flat.obj K) V.left F := by
  constructor
  · intro h
    refine ⟨stdSimplex_hom_ext_on_vertices ?_, ?_⟩
    · intro z
      let a := SSet.yonedaEquiv.symm z
      let v := SSet.yonedaEquiv (a ≫ snd _ _)
      let s := lift (𝟙 U.left.obj) (SSet.const v)
      have ha : a = (a ≫ fst _ _) ≫ s := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [s]
        · rw [Category.assoc, lift_snd, SSet.comp_const]
          rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      have hEq : a ≫ F ≫ V.hom.hom = a ≫ fst _ _ ≫ U.hom.hom := by
        calc
          a ≫ F ≫ V.hom.hom = (a ≫ fst _ _) ≫ ((s ≫ F) ≫ V.hom.hom) := by
            rw [← Category.assoc (a ≫ fst _ _), ← Category.assoc (a ≫ fst _ _), ← ha, Category.assoc]
          _ = a ≫ fst _ _ ≫ U.hom.hom := by rw [(h v).1, Category.assoc]
      exact (by
        simpa only [SSet.yonedaEquiv_comp, a, Equiv.apply_symm_apply] using
          congrArg (fun m ↦ SSet.yonedaEquiv m) hEq)
    · intro c hc₁ hc₂
      obtain ⟨v, hv⟩ := hc₂
      let s := lift (𝟙 U.left.obj) (SSet.const v)
      have hc : c = (c ≫ fst _ _) ≫ s := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [s]
        · simpa only [s, Category.assoc, lift_snd, SSet.comp_const] using hv.symm
      rw [hc, Category.assoc]
      exact (h v).2 _ hc₁
  · rintro ⟨hBase, hMarked⟩ v
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, hBase, lift_fst_assoc, Category.id_comp]
    · intro e he
      rw [← Category.assoc]
      apply hMarked
      · rwa [Category.assoc, lift_fst, Category.comp_id]
      · exact ⟨v, by rw [Category.assoc, lift_snd, SSet.comp_const]⟩

/-- The full subcategory of the ordinary unmarked exponential on maps over the simplex
that preserve the given marking. -/
@[expose]
noncomputable def mapOverFullSubcategory (U V : MarkedSSetOver (Δ[n] : SSet.{u})) :
    ((ihom U.left.obj).obj V.left.obj).Subcomplex :=
  fullSubcategory _ (fun v ↦ IsMapOver U V
    ((functionSpaceVertexEquiv U.left.obj V.left.obj).symm (HomotopyCategory.objEquiv v)))

/-- The inclusion of the flat marked mapping space into the ordinary exponential. -/
abbrev flatMapOverInclusion (U V : MarkedSSetOver S) :
    (flatMapOver U V : SSet.{u}) ⟶ (ihom U.left.obj).obj V.left.obj :=
  (flatMapOver U V).ι ≫ (ihomSubcomplex U.left V.left).ι

set_option backward.isDefEq.respectTransparency false in
private theorem mem_mapOverFullSubcategory_iff (U V : MarkedSSetOver (Δ[n] : SSet.{u}))
    {d : SimplexCategoryᵒᵖ} (z : ((ihom U.left.obj).obj V.left.obj).obj d) :
    z ∈ (mapOverFullSubcategory U V).obj d ↔
      (uncurry (SSet.yonedaEquiv.symm z) ≫ V.hom.hom = fst _ _ ≫ U.hom.hom) ∧
        IsMarkedTensorHom U.left (flat.obj (stdSimplex.obj d.unop)) V.left
          (uncurry (SSet.yonedaEquiv.symm z)) := by
  obtain ⟨d⟩ := d
  rw [← isMapOver_slices_iff]
  change (∀ v : ⦋0⦌ ⟶ d, IsMapOver U V
    ((functionSpaceVertexEquiv _ _).symm (((ihom U.left.obj).obj V.left.obj).map v.op z))) ↔ _
  simp only [slice_uncurry]
  let E := (ihom U.left.obj).obj V.left.obj
  have hApp (v : (stdSimplex.obj d) _⦋0⦌) :
      (SSet.yonedaEquiv.symm z).app (op ⦋0⦌) v = E.map (stdSimplex.objEquiv v).op z :=
    @SSet.yonedaEquiv_symm_app E d ⦋0⦌ z v
  constructor
  · intro h v
    rw [hApp]
    exact h (stdSimplex.objEquiv v)
  · intro h v
    specialize h (stdSimplex.objEquiv.symm v)
    rwa [hApp, Equiv.apply_symm_apply] at h


private theorem range_flatMapOverInclusion (U V : MarkedSSetOver (Δ[n] : SSet.{u})) :
    Subcomplex.range (flatMapOverInclusion U V) = mapOverFullSubcategory U V := by
  ext d z
  rw [mem_mapOverFullSubcategory_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    have hz : SSet.yonedaEquiv.symm x ≫ (ihomSubcomplex U.left V.left).ι =
        SSet.yonedaEquiv.symm x.val := by rw [SSet.yonedaEquiv_symm_comp]; rfl
    change (uncurry (SSet.yonedaEquiv.symm x.val) ≫ V.hom.hom = fst _ _ ≫ U.hom.hom) ∧ _
    exact ⟨by simpa only [hz] using (mem_flatMapOver_iff U V x).1 hx, x.property⟩
  · rintro ⟨hb, hm⟩
    let x : (MarkedSSet.flatMap U.left V.left).obj d := ⟨z, hm⟩
    have hz : SSet.yonedaEquiv.symm x ≫ (ihomSubcomplex U.left V.left).ι =
        SSet.yonedaEquiv.symm z := by rw [SSet.yonedaEquiv_symm_comp]; rfl
    exact ⟨⟨x, (mem_flatMapOver_iff U V x).2 (by simpa only [hz] using hb)⟩, rfl⟩

/-- The actual flat marked mapping space is the full subcategory of the unmarked
exponential on marked maps over the simplex. -/
noncomputable def flatMapOverFullSubcategoryIso (U V : MarkedSSetOver (Δ[n] : SSet.{u})) :
    (flatMapOver U V : SSet.{u}) ≅ (mapOverFullSubcategory U V : SSet.{u}) :=
  asIso (Subfunctor.toRange (flatMapOverInclusion U V)) ≪≫
    eqToIso (congrArg SSet.Subcomplex.toSSet (range_flatMapOverInclusion U V))

@[reassoc]
theorem flatMapOverFullSubcategoryIso_hom_ι (U V : MarkedSSetOver (Δ[n] : SSet.{u})) :
    (flatMapOverFullSubcategoryIso U V).hom ≫ (mapOverFullSubcategory U V).ι =
      flatMapOverInclusion U V := by
  unfold flatMapOverFullSubcategoryIso
  obtain e := range_flatMapOverInclusion U V
  change Subfunctor.toRange (flatMapOverInclusion U V) ≫
    eqToHom (congrArg SSet.Subcomplex.toSSet e) ≫ (mapOverFullSubcategory U V).ι = _
  have h : eqToHom (congrArg SSet.Subcomplex.toSSet e) ≫ (mapOverFullSubcategory U V).ι =
      (Subcomplex.range (flatMapOverInclusion U V)).ι := by
    generalize mapOverFullSubcategory U V = W at e ⊢
    subst W
    simp
  rw [h, Subfunctor.toRange_ι]

private theorem flatMapOverInclusion_precomp {U U' : MarkedSSetOver S} (f : U ⟶ U')
    (V : MarkedSSetOver S) :
    flatMapOverPrecomp f V ≫ flatMapOverInclusion U V =
      flatMapOverInclusion U' V ≫ (pre f.left.hom).app V.left.obj := by
  have h := congrArg MarkedSSet.Hom.hom
    (markedMapOverEquiv_comp_precomp f V (𝟙 (markedMapOver U' V)))
  simp only [Category.id_comp, markedMapOverEquiv_apply_coe, comp_hom, whiskerRight_hom] at h
  change tensorHomUnderlying (uncurryHom (markedMapOverPrecomp f V ≫ comapHom _ _)) =
    f.left.hom ▷ _ ≫ tensorHomUnderlying (uncurryHom ((𝟙 _) ≫ comapHom _ _)) at h
  simp only [Category.id_comp, tensorHomUnderlying_uncurryHom, comp_hom] at h
  apply uncurry_injective
  rw [uncurry_pre_app]
  exact h


private theorem isMapOver_of_isomorphic_functions (U : MarkedSSetOver (Δ[n] : SSet.{u}))
    {r : Y ⟶ (Δ[n] : SSet.{u})} (hr : IsCartesianFibration r)
    {f g : U.left.obj ⟶ Y}
    (i : HomotopyCategory.mk (functionSpaceVertexEquiv U.left.obj Y f) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv U.left.obj Y g))
    (hg : IsMapOver U (MarkedSSetOver.mk (natural r hr) r) g) :
    IsMapOver U (MarkedSSetOver.mk (natural r hr) r) f := by
  let : (Δ[n] : SSet.{u}).Quasicategory := quasicategory_stdSimplex n
  let : InnerFibration r := hr.innerFibration
  let : Y.Quasicategory := quasicategory_of_innerFibration r
  let E := (ihom U.left.obj).obj Y
  let : E.Quasicategory := inferInstance
  let j := (mapHomotopyCategory ((ihom U.left.obj).map r)).mapIso i
  have hj₀ : (mapHomotopyCategory ((ihom U.left.obj).map r)).obj
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f)) =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (f ≫ r)) :=
    congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_post f r)
  have hj₁ : (mapHomotopyCategory ((ihom U.left.obj).map r)).obj
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ g)) =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (g ≫ r)) :=
    congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_post g r)
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom i.hom
  let w := SSet.yonedaEquiv.symm a.edge
  let H := uncurry w
  refine ⟨(stdSimplex_hom_eq_of_homotopyIso (eqToIso hj₀.symm ≪≫ j ≪≫ eqToIso hj₁)).trans hg.1,
    fun e he ↦ ?_⟩
  have hVert (x : U.left.obj _⦋0⦌) :
      IsCartesianEdge r (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H) := by
    rw [← comp_evalAtVertex, show w = SSet.yonedaEquiv.symm a.edge from rfl,
      SSet.yonedaEquiv_symm_comp]
    exact cartesian_of_equivalence hr (a.map (evalAtVertex x Y))
      (map_equivalence _ _ (ha.symm ▸ i.isIso_hom))
  have hZero : SSet.ι₀ ≫ H = f := by
    rw [show SSet.ι₀ = lift (𝟙 U.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from rfl,
      show H = uncurry w from rfl, slice_uncurry]
    have hApp : w.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = E.δ 1 a.edge :=
      calc
        _ = E.map (stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm 0)).op a.edge :=
          @SSet.yonedaEquiv_symm_app E ⦋1⦌ ⦋0⦌ a.edge (stdSimplex.obj₀Equiv.symm 0)
        _ = _ := by
          rw [show stdSimplex.objEquiv (stdSimplex.obj₀Equiv.{u}.symm 0) =
            SimplexCategory.δ (1 : Fin 2) by decide]
          rfl
    rw [hApp, a.src_eq]
    exact Equiv.symm_apply_apply _ _
  have hOne : SSet.ι₁ ≫ H = g := by
    rw [show SSet.ι₁ = lift (𝟙 U.left.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from rfl,
      show H = uncurry w from rfl, slice_uncurry]
    have hApp : w.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = E.δ 0 a.edge :=
      calc
        _ = E.map (stdSimplex.objEquiv (stdSimplex.obj₀Equiv.symm 1)).op a.edge :=
          @SSet.yonedaEquiv_symm_app E ⦋1⦌ ⦋0⦌ a.edge (stdSimplex.obj₀Equiv.symm 1)
        _ = _ := by
          rw [show stdSimplex.objEquiv (stdSimplex.obj₀Equiv.{u}.symm 1) =
            SimplexCategory.δ (0 : Fin 2) by decide]
          rfl
    rw [hApp, a.tgt_eq]
    exact Equiv.symm_apply_apply _ _
  have hEnd : IsCartesianEdge r (e ≫ SSet.ι₁ ≫ H) := by
    rw [hOne]
    exact hg.2 e he
  have hStart := SimplicialSliceCylinder.isCartesianEdge_timeZero_of_timeOne hr H hVert e hEnd
  rwa [hZero] at hStart

end MarkedSSet


/-- Precomposition with the quasi-equivalence detects both lying over the original
simplex and preserving marked edges. -/
theorem isMapOver_cartesianMappingSimplexComparison_iff
    (h : IsCartesianMappingSimplexQuasiEquivalence D p q)
    {r : Y ⟶ (Δ[n] : SSet.{u})} (hr : IsCartesianFibration r) (f : X ⟶ Y) :
    MarkedSSet.IsMapOver (markedCartesianMappingSimplexOver D)
      (MarkedSSetOver.mk (MarkedSSet.natural r hr) r) (q ≫ f) ↔
    MarkedSSet.IsMapOver
      (MarkedSSetOver.mk (MarkedSSet.natural p ((isCartesianFibration_iff_shared p).2 h.cartesian)) p)
      (MarkedSSetOver.mk (MarkedSSet.natural r hr) r) f := by
  let hp := (isCartesianFibration_iff_shared p).2 h.cartesian
  change ((q ≫ f) ≫ r = cartesianMappingSimplexProjection D ∧
    ∀ e ∈ cartesianMappingSimplexMarkedEdges D, IsCartesianEdge r (e ≫ q ≫ f)) ↔
      (f ≫ r = p ∧ ∀ e, IsCartesianEdge p e → IsCartesianEdge r (e ≫ f))
  constructor
  · rintro ⟨hBase, hMarked⟩
    have hf : f ≫ r = p :=
      stdSimplex_hom_ext_of_categoricalEquivalence q
        (categoricalEquivalence_cartesianMappingSimplexQuasiEquivalence h)
        (by rwa [← Category.assoc, h.overBase])
    refine ⟨hf, fun e he ↦ ?_⟩
    let : (Δ[n] : SSet.{u}).Quasicategory := quasicategory_stdSimplex n
    let : InnerFibration p := hp.innerFibration
    let : X.Quasicategory := quasicategory_of_innerFibration p
    let b := e ≫ p
    let a := stdSimplex.objEquiv (SSet.yonedaEquiv b)
    let i := mappingSimplexLastVertex a
    let v := cartesianMappingSimplexVertexMap i
    have hδ : SimplexCategory.δ (0 : Fin 2) ≫ a = SimplexCategory.const ⦋0⦌ ⦋n⦌ i := by
      ext j
      change Fin 1 at j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    have hBaseTarget : (stdSimplex.δ (0 : Fin 2) ≫ e) ≫ p = (𝟙 _) ≫ v := by
      have hb : stdSimplex.map a = b := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_map, Equiv.symm_apply_apply]
      rw [Category.id_comp, Category.assoc]
      change stdSimplex.map (SimplexCategory.δ 0) ≫ b = v
      rw [← hb, ← Functor.map_comp, hδ]
    let F := pullback p v
    let : F.Quasicategory := quasicategory_of_innerFibration (pullback.snd p v)
    let y : (Δ[0] : SSet.{u}) ⟶ F := pullback.lift _ _ hBaseTarget
    let c := cartesianMappingSimplexFiberComparison D p q h.overBase i
    let : (mapHomotopyCategory c).IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences c
        (h.fiberwise i)).isEquivalence_mapHomotopyCategory
    obtain ⟨z, ⟨iso⟩⟩ := (inferInstance : (mapHomotopyCategory c).EssSurj).mem_essImage
      (HomotopyCategory.mk (SSet.yonedaEquiv y))
    let x := HomotopyCategory.objEquiv z
    obtain ⟨em, hm, hb, ht⟩ := exists_marked_lift_at_fiber_vertex (D := D) b x
    have hpBase : (em ≫ q) ≫ p = e ≫ p := by rw [Category.assoc, h.overBase, hb]
    let incl := pullback.fst p v
    have hs : incl.app (op ⦋0⦌) (c.app (op ⦋0⦌) x) =
        X.δ 0 (SSet.yonedaEquiv (em ≫ q)) := by
      change (c ≫ incl).app (op ⦋0⦌) x = _
      rw [cartesianMappingSimplexFiberComparison_fst, ← stdSimplex.yonedaEquiv_δ_comp]
      have hh := congrArg (· ≫ q) ht
      rw [Category.assoc] at hh
      rw [hh, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have hy : incl.app (op ⦋0⦌) (SSet.yonedaEquiv y) = X.δ 0 (SSet.yonedaEquiv e) := by
      rw [← SSet.yonedaEquiv_comp, show y ≫ incl = _ from pullback.lift_fst _ _ _,
        stdSimplex.yonedaEquiv_δ_comp]
    let iso' : HomotopyCategory.mk (X.δ 0 (SSet.yonedaEquiv (em ≫ q))) ≅
        HomotopyCategory.mk (X.δ 0 (SSet.yonedaEquiv e)) :=
      eqToIso (congrArg HomotopyCategory.mk hs.symm) ≪≫
        (mapHomotopyCategory incl).mapIso iso ≪≫ eqToIso (congrArg HomotopyCategory.mk hy)
    obtain ⟨u, hu⟩ := exists_edge_of_homotopyCategory_hom iso'.hom
    have huIso : IsIso (HomotopyCategory.homMk u) := by rw [hu]; exact iso'.isIso_hom
    exact preserves_cartesian_of_marked_transition hp hr hf he (h.carriesMarked em hm)
      (by simpa only [Category.assoc] using hMarked em hm) hpBase u huIso
  · rintro ⟨hf, hMarked⟩
    refine ⟨by rw [Category.assoc, hf, h.overBase], fun e he ↦ ?_⟩
    simpa only [Category.assoc] using hMarked (e ≫ q) (h.carriesMarked e he)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 450000 in
/-- HTT Proposition 3.2.2.14. The marked lift of a quasi-equivalence from the
Cartesian mapping simplex is a Cartesian equivalence over its original base. -/
theorem isCartesianEquivalence_markedCartesianMappingSimplexComparison
    (h : IsCartesianMappingSimplexQuasiEquivalence D p q) :
    MarkedSSet.IsCartesianEquivalence (markedCartesianMappingSimplexComparison h) := by
  intro Y r hr
  let V := MarkedSSetOver.mk (MarkedSSet.natural r hr) r
  let m := markedCartesianMappingSimplexComparison h
  let U := markedCartesianMappingSimplexOver D
  let U' := MarkedSSetOver.mk (MarkedSSet.natural p ((isCartesianFibration_iff_shared p).2 h.cartesian)) p
  let F := (ihom X).obj Y
  let G := (ihom (cartesianMappingSimplex D)).obj Y
  let t := (pre q).app Y
  let e := MarkedSSet.flatMapOverFullSubcategoryIso U' V
  let e' := MarkedSSet.flatMapOverFullSubcategoryIso U V
  let a := MarkedSSet.flatMapOverPrecomp m V
  let b := e.inv ≫ a ≫ e'.hom
  let : (Δ[n] : SSet.{u}).Quasicategory := quasicategory_stdSimplex n
  let : InnerFibration r := hr.innerFibration
  let : Y.Quasicategory := quasicategory_of_innerFibration r
  let : F.Quasicategory := inferInstance
  let : G.Quasicategory := inferInstance
  let P : ObjectProperty F.HomotopyCategory := fun z ↦
    MarkedSSet.IsMapOver U' V ((functionSpaceVertexEquiv X Y).symm (HomotopyCategory.objEquiv z))
  let Q : ObjectProperty G.HomotopyCategory := fun z ↦
    MarkedSSet.IsMapOver U V
      ((functionSpaceVertexEquiv (cartesianMappingSimplex D) Y).symm (HomotopyCategory.objEquiv z))
  have ht : categoricalEquivalences t :=
    (categoricalEquivalences_iff_pre q).1 (categoricalEquivalence_cartesianMappingSimplexQuasiEquivalence h) Y
  have hSq : b ≫ (fullSubcategory G Q).ι = (fullSubcategory F P).ι ≫ t := by
    have hw : a ≫ MarkedSSet.flatMapOverInclusion U V = MarkedSSet.flatMapOverInclusion U' V ≫ t := by
      rw [show t = (pre m.left.hom).app Y by
        rw [markedCartesianMappingSimplexComparison_left_hom], show a = MarkedSSet.flatMapOverPrecomp m V from rfl]
      exact MarkedSSet.flatMapOverInclusion_precomp m V
    change (e.inv ≫ a ≫ e'.hom) ≫ (MarkedSSet.mapOverFullSubcategory U V).ι =
      (MarkedSSet.mapOverFullSubcategory U' V).ι ≫ t
    calc
      _ = e.inv ≫ a ≫ MarkedSSet.flatMapOverInclusion U V := by
        simp only [Category.assoc, show e'.hom ≫ (MarkedSSet.mapOverFullSubcategory U V).ι = _ from
          MarkedSSet.flatMapOverFullSubcategoryIso_hom_ι U V]
      _ = e.inv ≫ (MarkedSSet.flatMapOverInclusion U' V) ≫ t := by rw [hw]
      _ = _ := by
        have hι : e.hom ≫ (MarkedSSet.mapOverFullSubcategory U' V).ι =
            MarkedSSet.flatMapOverInclusion U' V :=
          MarkedSSet.flatMapOverFullSubcategoryIso_hom_ι U' V
        rw [← hι, Category.assoc e.hom, e.inv_hom_id_assoc]
  have hReflect (x : F _⦋0⦌) : Q (HomotopyCategory.mk (t.app (op ⦋0⦌) x)) →
      P (HomotopyCategory.mk x) := by
    let f := (functionSpaceVertexEquiv X Y).symm x
    have hx : functionSpaceVertexEquiv X Y f = x := Equiv.apply_symm_apply _ _
    change MarkedSSet.IsMapOver U V
      ((functionSpaceVertexEquiv (cartesianMappingSimplex D) Y).symm (t.app (op ⦋0⦌) x)) →
      MarkedSSet.IsMapOver U' V f
    rw [← hx, show t = (pre q).app Y from rfl, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    exact (isMapOver_cartesianMappingSimplexComparison_iff h hr f).1
  have hSat {x y : G.HomotopyCategory} (i : x ≅ y) (hy : Q y) : Q x := by
    induction x using HomotopyCategory.rec with
    | mk x =>
      induction y using HomotopyCategory.rec with
      | mk y =>
        let f := (functionSpaceVertexEquiv (cartesianMappingSimplex D) Y).symm x
        let g := (functionSpaceVertexEquiv (cartesianMappingSimplex D) Y).symm y
        have hi : HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f) ≅
            HomotopyCategory.mk (functionSpaceVertexEquiv _ _ g) :=
          eqToIso (congrArg HomotopyCategory.mk (Equiv.apply_symm_apply _ _)) ≪≫ i ≪≫
            eqToIso (congrArg HomotopyCategory.mk (Equiv.apply_symm_apply _ _).symm)
        exact MarkedSSet.isMapOver_of_isomorphic_functions U hr hi hy
  have hb := categoricalEquivalence_of_fullSubcategory_square P Q t ht b hSq hReflect hSat
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  have ha := categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e.hom)
    (categoricalEquivalences.comp_mem _ _ hb (categoricalEquivalences.of_isIso e'.inv))
  have hh : e.hom ≫ b ≫ e'.inv = a := by
    simp only [b, Category.assoc, e.hom_inv_id_assoc, e'.hom_inv_id]
    exact Category.comp_id _
  rwa [hh] at ha

end HigherToposTheory
