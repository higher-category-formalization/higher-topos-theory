module

public import HigherToposTheory.Chapter6.SliceClassifyingTopos
public import HigherToposTheory.Chapter7.InfinityToposPoints

import HigherToposTheory.Chapter2.LeftFibrationTransport
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# The printed Corollary 6.3.5.6 fails

HTT Corollary 6.3.5.6 (April 9, 2017, printed p. 618) says that for an object `U` of an ∞-topos `X`
with `π* : X ⟶ X_{/U}` right adjoint to the projection, the composition with `π*` is a left
fibration `Fun*(X_{/U}, Z) ⟶ Fun*(X, Z)` for every ∞-topos `Z`. The composition is a left fibration
only up to an equivalence of its source; that corrected statement is
`exists_leftFibration_inverseImageRestriction_slice`. This file refutes the printed statement.

- `exists_not_isLeftFibration_inverseImageRestriction_of_not_mono`: if an inverse image functor
  `f : X ⟶ Y` between ∞-topoi is not a monomorphism of simplicial sets, then the composition with
  `f` is not a left fibration `Fun*(Y, Z) ⟶ Fun*(X, Z)` for some ∞-topos `Z`.
- `slice_simplex_ext_of_isEmpty`: two simplices of the slice of the ∞-category of spaces over an
  empty Kan complex with the same vertices are equal. In particular parallel edges are equal.
- `not_mono_of_isEmpty`: no functor from the ∞-category of spaces to such a slice is a
  monomorphism. The two maps from the point to the discrete space with two points are different
  edges with the same vertices.
- `exists_not_isLeftFibration_inverseImageRestriction_slice_of_isEmpty`: the printed statement fails
  for every geometric morphism from the slice over an empty space.
- `not_printed_corollary_6_3_5_6`: the printed statement is false.

The comparison is on edges. Two parallel edges of the ∞-category of spaces have parallel images
under any functor to the slice, and parallel edges of the slice are equal. The two maps from the
point to the discrete space with two points therefore have the same image, so no `π*` is a
monomorphism of simplicial sets, and the composition with `π*` is not a left fibration for a
suitable `Z`.

The counterexample is due to the report in Hub #3571. The criterion by monomorphisms and the test
in degree one follow the audit of u9lyfish there, and the description of the simplices of the slice
is adapted from the computation of Yonoha in the same thread.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra Opposite SSet
open MorphismProperty
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace SliceLeftFibrationCounterexample

noncomputable section

/-! ### Left fibrations and strict fibres -/

/-- A left fibration lifts the target of an edge whose source is lifted. -/
theorem exists_vertex_of_isLeftFibration {E B : SSet.{u}} {q : E ⟶ B} (hq : IsLeftFibration q)
    {x y : B _⦋0⦌} (e : Edge x y) (a : E _⦋0⦌) (ha : q.app (op ⦋0⦌) a = x) :
    ∃ w : E _⦋0⦌, q.app (op ⦋0⦌) w = y := by
  obtain ⟨-, b, -, -, -⟩ := exists_leftFibrationTransport_lift q hq e
  let t : (Δ[0] : SSet.{u}) ⟶ pullback q (yonedaEquiv.symm x) :=
    pullback.lift (yonedaEquiv.symm a) (𝟙 _) (by
      rw [Category.id_comp, SSet.yonedaEquiv_symm_comp, ha])
  refine ⟨yonedaEquiv (t ≫ b ≫ pullback.fst q (yonedaEquiv.symm y)), ?_⟩
  have h : (t ≫ b ≫ pullback.fst q (yonedaEquiv.symm y)) ≫ q = yonedaEquiv.symm y := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
    exact (congrArg (· ≫ yonedaEquiv.symm y)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
  rw [← SSet.yonedaEquiv_comp, h, Equiv.apply_symm_apply]

/-- A simplicial set with a trivial Kan fibration to an ∞-category is an ∞-category. -/
private theorem quasicategory_of_trivialKanFibrations {A B : SSet.{u}} [B.Quasicategory] {q : A ⟶ B}
    (hq : trivialKanFibrations q) : A.Quasicategory := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hq
  refine ⟨fun n i σ₀ h0 hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling' (σ₀ ≫ q) h0 hn
  have := hq _ (show monomorphisms SSet.{u} (Λ[n + 2, i].ι) from
    (inferInstance : Mono (Λ[n + 2, i].ι)))
  have sq : CommSq σ₀ (Λ[n + 2, i].ι) q τ := ⟨hτ⟩
  exact ⟨sq.lift, sq.fac_left.symm⟩

/-- A categorical equivalence of ∞-categories is an inverse image functor. -/
private theorem isInverseImageFunctor_of_categoricalEquivalences {Y Z : SSet.{u + 1}}
    [Y.Quasicategory] [Z.Quasicategory] {e : Y ⟶ Z} (he : categoricalEquivalences e) :
    IsInverseImageFunctor e :=
  ⟨fun q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq,
    LeftExactInfinityCategories.isLeftExact_of_categoricalEquivalences he⟩

/-- An edge of `Fun(X, Z)` between inverse image functors is an edge of `Fun*(X, Z)`. -/
private theorem exists_edge_inverseImageVertex {X Z : SSet.{u + 1}} {F G : X ⟶ Z}
    (hF : IsInverseImageFunctor F) (hG : IsInverseImageFunctor G)
    (e : Edge (functionSpaceVertexEquiv X Z F) (functionSpaceVertexEquiv X Z G)) :
    Nonempty (Edge (inverseImageVertex hF) (inverseImageVertex hG)) := by
  obtain ⟨P, hP⟩ := exists_inverseImageFunctors_eq X Z
  have hmem : e.edge ∈ (inverseImageFunctors X Z).obj (op ⦋1⦌) := by
    rw [hP, mem_fullSubcategory_obj]
    intro v
    obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      rw [SimplexCategory.eq_const_of_zero v]
      generalize v.toOrderHom 0 = k
      fin_cases k
      · exact Or.inl (SimplexCategory.δ_one_eq_const).symm
      · exact Or.inr (SimplexCategory.δ_zero_eq_const).symm
    · have h := e.src_eq
      change ((ihom X).obj Z).map (SimplexCategory.δ 1).op e.edge = _ at h
      rw [h, ← inverseImageVertex_val hF]
      exact (mem_fullSubcategory_obj_zero _ _).1 (hP ▸ (inverseImageVertex hF).property)
    · have h := e.tgt_eq
      change ((ihom X).obj Z).map (SimplexCategory.δ 0).op e.edge = _ at h
      rw [h, ← inverseImageVertex_val hG]
      exact (mem_fullSubcategory_obj_zero _ _).1 (hP ▸ (inverseImageVertex hG).property)
  exact ⟨Edge.mk ⟨e.edge, hmem⟩ (Subtype.ext (e.src_eq.trans (inverseImageVertex_val hF).symm))
    (Subtype.ext (e.tgt_eq.trans (inverseImageVertex_val hG).symm))⟩

/-! ### Composition with a functor which is not a monomorphism -/

/-- Let `f : X ⟶ Y` be an inverse image functor between ∞-topoi which is not a monomorphism of
simplicial sets. Then there is an ∞-topos `Z` such that the composition with `f` is not a left
fibration `Fun*(Y, Z) ⟶ Fun*(X, Z)`.

Factor `f` as a monomorphism `i : X ⟶ Z` followed by a trivial Kan fibration `q : Z ⟶ Y`, and let
`s` be a section of `q`. Then `f ≫ s` and `i` are homotopic inverse image functors, and `f ≫ s` is
the image of `s`. A lift of this equivalence with source `s` would end at a functor `F` with
`f ≫ F = i`, and then `f` would be a monomorphism. -/
theorem exists_not_isLeftFibration_inverseImageRestriction_of_not_mono {X Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) [X.Quasicategory] {f : X ⟶ Y}
    (hf : IsInverseImageFunctor f) (hmono : ¬ Mono f) :
    ∃ Z : SSet.{u + 1}, IsInfinityTopos.{u, u + 1} Z ∧
      ¬ IsLeftFibration (inverseImageRestriction hf Z) := by
  have := hY.quasicategory_ambient
  let d := factorizationData (monomorphisms SSet.{u + 1}) trivialKanFibrations.{u + 1} f
  have hq : trivialKanFibrations d.p := d.hp
  have hq' : (monomorphisms SSet.{u + 1}).rlp d.p := by
    rw [SSet.rlp_monomorphisms]
    exact hq
  have hqCat : categoricalEquivalences d.p := SSet.categoricalEquivalence_of_rlp_monomorphisms hq'
  have : Mono d.i := d.hi
  have : d.Z.Quasicategory := quasicategory_of_trivialKanFibrations hq
  refine ⟨d.Z, IsInfinityTopos.of_categoricalEquivalences_target hqCat hY, fun hP ↦ hmono ?_⟩
  -- A section of the trivial Kan fibration.
  obtain ⟨s, hs⟩ : ∃ s : Y ⟶ d.Z, s ≫ d.p = 𝟙 Y := by
    have := hq' _ (show monomorphisms SSet.{u + 1} (initial.to Y) from
      (inferInstance : Mono (initial.to Y)))
    have sq : CommSq (initial.to d.Z) (initial.to Y) d.p (𝟙 Y) := ⟨initialIsInitial.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩
  have hsCat : categoricalEquivalences s :=
    categoricalEquivalences.of_postcomp s d.p hqCat (by
      rw [hs]
      exact categoricalEquivalences.id_mem Y)
  have hs' : IsInverseImageFunctor s := isInverseImageFunctor_of_categoricalEquivalences hsCat
  have hff : SimplicialMap.IsFullyFaithful d.p :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hqCat)).1
  have hH : AreHomotopic (f ≫ s) d.i := by
    refine AreHomotopic.of_comp_isFullyFaithful hff ?_
    rw [Category.assoc, hs, Category.comp_id, d.fac]
    exact AreHomotopic.refl f
  have hi : IsInverseImageFunctor d.i :=
    ⟨fun c hc ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences hqCat (c ≫ d.i)).1
        ((congrArg IsColimitDiagram
          ((Category.assoc _ _ _).trans (congrArg (c ≫ ·) d.fac))).mpr (hf.1 c hc)),
      (hf.comp hs').2.of_homotopic hH⟩
  -- The equivalence from `f ≫ s` to `i` in `Fun*(X, Z)`.
  have := functorSimplicialSet_quasicategory X d.Z
  obtain ⟨κ⟩ := hH
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at κ
  obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom κ.hom
  obtain ⟨e'⟩ := exists_edge_inverseImageVertex (hf.comp hs') hi e
  obtain ⟨w, hw⟩ := exists_vertex_of_isLeftFibration hP e' (inverseImageVertex hs') (by
    apply Subtype.ext
    have h := congrArg (fun φ ↦ φ.app (op ⦋0⦌) (inverseImageVertex hs'))
      (inverseImageRestriction_ι hf d.Z)
    refine (h.trans ?_).trans (inverseImageVertex_val _).symm
    exact (congrArg (((pre f).app d.Z).app (op ⦋0⦌)) (inverseImageVertex_val hs')).trans
      (functionSpaceVertexEquiv_pre f s))
  obtain ⟨w, hw'⟩ := w
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv Y d.Z).surjective w
  have h := congrArg (fun φ ↦ φ.app (op ⦋0⦌) ⟨_, hw'⟩) (inverseImageRestriction_ι hf d.Z)
  have hfF : f ≫ F = d.i := by
    apply (functionSpaceVertexEquiv X d.Z).injective
    rw [← functionSpaceVertexEquiv_pre f F]
    exact h.symm.trans ((congrArg Subtype.val hw).trans (inverseImageVertex_val hi))
  have : Mono (f ≫ F) := hfF ▸ d.hi
  exact mono_of_mono f F

/-! ### Simplices of an overcategory of a vertex -/

section Overcategory

open LeanFormalizations.Quasicategories AugmentedSimplexCategory
open scoped CategoryTheory.Prod

variable {S : SSet.{u}}

/-- An `n`-simplex of the overcategory `S_{/x}` as an `(n + 1)`-simplex of `S`. -/
def sliceSimplex (x : S _⦋0⦌) {n : ℕ}
    (z : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S)) _⦋n⦌) : S _⦋n + 1⦌ :=
  yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫
    (simplicialOvercategorySimplexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S) ⦋n⦌ z).val)

theorem sliceSimplex_injective (x : S _⦋0⦌) (n : ℕ) :
    Function.Injective (sliceSimplex x (n := n)) := by
  intro z z' h
  have h' := (cancel_epi _).1 (yonedaEquiv.injective h)
  exact (simplicialOvercategorySimplexEquiv _ _).injective (Subtype.ext h')

/-- The last vertex of the simplex of `S` is `x`. -/
theorem sliceSimplex_apex (x : S _⦋0⦌) {n : ℕ}
    (z : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S)) _⦋n⦌) :
    S.map (inr' ⦋n⦌ ⦋0⦌).op (sliceSimplex x z) = x := by
  change S.map (inr' ⦋n⦌ ⦋0⦌).op (yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫
    (simplicialOvercategorySimplexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S) ⦋n⦌ z).val)) = x
  rw [SSet.yonedaEquiv_naturality, ← simplicialJoinStdIso_inr, Category.assoc,
    Iso.hom_inv_id_assoc, (simplicialOvercategorySimplexEquiv _ ⦋n⦌ z).property,
    SSet.yonedaEquiv_const]

/-- A simplex operator `f` acts on the simplices of `S` by the join of `f` and a point. -/
theorem sliceSimplex_map (x : S _⦋0⦌) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (z : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S)) _⦋n⦌) :
    sliceSimplex x ((simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S)).map f.op z) =
      S.map (tensorHomOf f (𝟙 ⦋0⦌)).op (sliceSimplex x z) := by
  let v := (simplicialOvercategorySimplexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S) ⦋n⦌ z).val
  let e := simplicialJoinStdIso.{u} m 0
  let d := simplicialJoinStdIso.{u} n 0
  let a := tensorHomOf f (𝟙 ⦋0⦌)
  let h : simplicialJoin Δ[m] (Δ[0] : SSet.{u}) ⟶ simplicialJoin Δ[n] Δ[0] :=
    simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have w : h ≫ d.hom = e.hom ≫ SSet.stdSimplex.map a := by
    simpa [h, e, d, a] using simplicialJoinStdIso_naturality.{u} f (𝟙 ⦋0⦌)
  have w' : e.inv ≫ h = SSet.stdSimplex.map a ≫ d.inv := by
    apply (cancel_mono d.hom).1
    simp [Category.assoc, w]
  change SSet.yonedaEquiv (e.inv ≫ h ≫ v) = S.map a.op (SSet.yonedaEquiv (d.inv ≫ v))
  rw [SSet.yonedaEquiv_naturality, ← Category.assoc, w', Category.assoc]

private theorem inr'_apply_zero (n : ℕ) : (inr' ⦋n⦌ ⦋0⦌).toOrderHom 0 = Fin.last (n + 1) := by
  rw [inr'_eval]
  apply Fin.ext
  simp

private theorem tensorHomOf_apply_castSucc {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (k : Fin (m + 1)) :
    (tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom k.castSucc = (f.toOrderHom k).castSucc := by
  have w : inl' ⦋m⦌ ⦋0⦌ ≫ tensorHomOf f (𝟙 ⦋0⦌) = f ≫ inl' ⦋n⦌ ⦋0⦌ :=
    inl_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌) (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) f (𝟙 _)
  have v := congrArg (fun g ↦ SimplexCategory.Hom.toOrderHom g k) w
  have hl : ∀ (p : ℕ) (j : Fin (p + 1)), (inl' ⦋p⦌ ⦋0⦌).toOrderHom j = j.castSucc := by
    intro p j
    rw [inl'_eval]
    apply Fin.ext
    rfl
  change (tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom ((inl' ⦋m⦌ ⦋0⦌).toOrderHom k) =
    (inl' ⦋n⦌ ⦋0⦌).toOrderHom (f.toOrderHom k) at v
  simpa only [hl] using v

end Overcategory

/-! ### The slice of the ∞-category of spaces over an empty space -/

section EmptySpace

open EnrichedCategory EnrichedOrdinaryCategory AugmentedSimplexCategory

private theorem isEmpty_obj {X : KanCat.{u}} (h : IsEmpty (X.obj _⦋0⦌)) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (X.obj.obj n) :=
  ⟨fun x ↦ h.elim (X.obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩

/-- The mapping space out of an empty Kan complex is a final object. -/
private def homIsTerminal {X : KanCat.{u}} (h : IsEmpty (X.obj _⦋0⦌)) (Y : KanCat.{u}) :
    IsTerminal (X ⟶[SSet.{u}] Y) := by
  change IsTerminal ((ihom X.obj).obj Y.obj)
  refine IsTerminal.ofUniqueHom (fun W ↦ curry
    { app := fun n ↦ ↾fun x ↦ ((isEmpty_obj h n).elim x.1)
      naturality := fun _ _ _ ↦ by
        ext x
        exact (isEmpty_obj h _).elim x.1 }) ?_
  intro W f
  apply uncurry_injective
  ext n x
  exact (isEmpty_obj h n).elim x.1

/-- A simplex of the ∞-category of spaces with empty vertices is determined by its vertices. -/
private def ofEmptyObjects {n : ℕ}
    (t : Fin (n + 1) → {X : KanCat.{u} // IsEmpty (X.obj _⦋0⦌)}) : spaces.{u} _⦋n⦌ where
  obj i := (t i.as.down).val
  map i j := (homIsTerminal (t i.as.down).property (t j.as.down).val).from _
  map_id i := (homIsTerminal (t i.as.down).property (t i.as.down).val).hom_ext _ _
  map_comp i _ k := (homIsTerminal (t i.as.down).property (t k.as.down).val).hom_ext _ _

private theorem isEmpty_of_last {n : ℕ} (F : spaces.{u} _⦋n⦌)
    (h : IsEmpty ((F.obj ⟨⟨Fin.last n⟩⟩).obj _⦋0⦌)) (j : Fin (n + 1)) :
    IsEmpty ((F.obj ⟨⟨j⟩⟩).obj _⦋0⦌) := by
  let e : SimplicialThickening.mk (ULift.up j : ULift.{u} (Fin (n + 1))) ⟶
      SimplicialThickening.mk (ULift.up (Fin.last n)) :=
    { I := Set.Icc _ _
      left := ⟨le_rfl, Fin.le_last _⟩
      right := ⟨Fin.le_last _, le_rfl⟩
      left_le := fun _ h ↦ h.1
      le_right := fun _ h ↦ h.2 }
  let φ : F.obj ⟨⟨j⟩⟩ ⟶ F.obj ⟨⟨Fin.last n⟩⟩ :=
    (eHomEquiv SSet.{u}).symm ((eHomEquiv SSet.{u} e) ≫ F.map _ _)
  exact ⟨fun x ↦ h.elim (φ.hom.app (op ⦋0⦌) x)⟩

private theorem ofEmptyObjects_obj {n : ℕ} (F : spaces.{u} _⦋n⦌)
    (h : IsEmpty ((F.obj ⟨⟨Fin.last n⟩⟩).obj _⦋0⦌)) :
    ofEmptyObjects (fun j ↦ ⟨F.obj ⟨⟨j⟩⟩, isEmpty_of_last F h j⟩) = F := by
  apply EnrichedFunctor.ext
  case h_obj =>
    intro i
    rfl
  case h_map =>
    intro i j
    exact (homIsTerminal (isEmpty_of_last F h i.as.down) (F.obj ⟨⟨j.as.down⟩⟩)).hom_ext _ _

/-- Two simplices of the ∞-category of spaces with the same vertices are equal if their last
vertex is an empty Kan complex. -/
theorem spaces_simplex_ext_of_isEmpty {n : ℕ} (F G : spaces.{u} _⦋n⦌)
    (h : IsEmpty ((F.obj ⟨⟨Fin.last n⟩⟩).obj _⦋0⦌))
    (hFG : ∀ j : Fin (n + 1), F.obj ⟨⟨j⟩⟩ = G.obj ⟨⟨j⟩⟩) : F = G := by
  have h' : IsEmpty ((G.obj ⟨⟨Fin.last n⟩⟩).obj _⦋0⦌) := hFG (Fin.last n) ▸ h
  rw [← ofEmptyObjects_obj F h, ← ofEmptyObjects_obj G h']
  exact congrArg ofEmptyObjects (funext fun j ↦ Subtype.ext (hFG j))

variable (U : spaces.{u} _⦋0⦌)

/-- **Simplices of the slice over an empty space.** Let `U` be an empty Kan complex. Two simplices
of the slice of the ∞-category of spaces over `U` with the same vertices are equal. -/
theorem slice_simplex_ext_of_isEmpty (hU : IsEmpty ((spaces.vertexEquiv U).obj _⦋0⦌)) {n : ℕ}
    (z z' : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋n⦌)
    (h : ∀ k : Fin (n + 1),
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op z =
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op z') : z = z' := by
  apply sliceSimplex_injective U n
  have hlast : ∀ w, (sliceSimplex U w).obj ⟨⟨Fin.last (n + 1)⟩⟩ = spaces.vertexEquiv U := by
    intro w
    have H := congrArg spaces.vertexEquiv (sliceSimplex_apex U w)
    change (sliceSimplex U w).obj ⟨⟨(inr' ⦋n⦌ ⦋0⦌).toOrderHom 0⟩⟩ = _ at H
    rwa [inr'_apply_zero] at H
  refine spaces_simplex_ext_of_isEmpty _ _ ((hlast z).symm ▸ hU) fun j ↦ ?_
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · rw [hlast, hlast]
  · have H := congrArg (fun F : spaces.{u} _⦋0 + 1⦌ ↦ F.obj ⟨⟨(0 : Fin 1).castSucc⟩⟩)
      (congrArg (sliceSimplex U) (h k))
    simp only [sliceSimplex_map] at H
    change (sliceSimplex U z).obj ⟨⟨(tensorHomOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ k)
        (𝟙 ⦋0⦌)).toOrderHom (0 : Fin 1).castSucc⟩⟩ =
      (sliceSimplex U z').obj ⟨⟨(tensorHomOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ k)
        (𝟙 ⦋0⦌)).toOrderHom (0 : Fin 1).castSucc⟩⟩ at H
    rwa [tensorHomOf_apply_castSucc] at H

/-- Two different edges of the ∞-category of spaces with the same vertices: the two maps from the
point to the discrete space with two points. -/
theorem exists_parallel_edges_spaces :
    ∃ a b : spaces.{u} _⦋1⦌, a ≠ b ∧ ∀ k : Fin 2,
      spaces.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op a =
        spaces.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op b := by
  let φ (c : Bool) : discreteKan PUnit.{u + 1} ⟶ discreteKan (ULift.{u} Bool) :=
    discreteKanFunctor.map (↾fun _ ↦ ULift.up c)
  refine ⟨(spacesEdgeOfHom (φ false)).edge, (spacesEdgeOfHom (φ true)).edge, fun h ↦ ?_, fun k ↦ ?_⟩
  · have h' : spacesEdgeOfHom (φ false) = spacesEdgeOfHom (φ true) := Edge.ext h
    have h'' := congrArg spacesHom h'
    rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at h''
    have := congrArg (fun ψ : discreteKan PUnit.{u + 1} ⟶ discreteKan (ULift.{u} Bool) ↦
      (ψ.hom.app (op ⦋0⦌) PUnit.unit : ULift.{u} Bool).down) h''
    exact Bool.false_ne_true this
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [← SimplexCategory.δ_one_eq_const]
      exact (spacesEdgeOfHom (φ false)).src_eq.trans (spacesEdgeOfHom (φ true)).src_eq.symm
    · rw [← SimplexCategory.δ_zero_eq_const]
      exact (spacesEdgeOfHom (φ false)).tgt_eq.trans (spacesEdgeOfHom (φ true)).tgt_eq.symm

/-- No functor from the ∞-category of spaces to its slice over an empty space is a monomorphism
of simplicial sets. -/
theorem not_mono_of_isEmpty (hU : IsEmpty ((spaces.vertexEquiv U).obj _⦋0⦌))
    (g : spaces.{u} ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) :
    ¬ Mono g := by
  intro hg
  obtain ⟨a, b, hab, h⟩ := exists_parallel_edges_spaces.{u}
  have hinj : Function.Injective (g.app (op ⦋1⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app g).1 hg (op ⦋1⦌))
  refine hab (hinj (slice_simplex_ext_of_isEmpty U hU _ _ fun k ↦ ?_))
  have n₁ := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op) a
  have n₂ := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op) b
  exact n₁.symm.trans ((congrArg (g.app (op ⦋0⦌)) (h k)).trans n₂)

/-! ### The printed corollary -/

/-- **The printed HTT Corollary 6.3.5.6 fails over an empty space.** Let `U` be an empty Kan
complex and let `π` be a geometric morphism from the slice of the ∞-category of spaces over `U` to
the ∞-category of spaces. Then there is an ∞-topos `Z` such that the composition with `π*` is not a
left fibration `Fun*(S_{/U}, Z) ⟶ Fun*(S, Z)`. This holds for every `π`, in particular for every
`π` whose inverse image is right adjoint to the projection of the slice. -/
theorem exists_not_isLeftFibration_inverseImageRestriction_slice_of_isEmpty
    (hU : IsEmpty ((spaces.vertexEquiv U).obj _⦋0⦌))
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) spaces.{u}) :
    ∃ Z : SSet.{u + 1}, IsInfinityTopos.{u, u + 1} Z ∧
      ¬ IsLeftFibration
        (inverseImageRestriction (IsInverseImageFunctor.of_geometricMorphism π) Z) :=
  exists_not_isLeftFibration_inverseImageRestriction_of_not_mono π.sourceTopos _
    (not_mono_of_isEmpty U hU _)

end EmptySpace

/-- **The printed HTT Corollary 6.3.5.6 is false.** It is not true that for every ∞-topos `X`,
every object `U` of `X`, every geometric morphism `π` whose inverse image `π*` is right adjoint to
the projection `X_{/U} ⟶ X` and every ∞-topos `Z`, the composition with `π*` is a left fibration
`Fun*(X_{/U}, Z) ⟶ Fun*(X, Z)`. The corrected statement is
`exists_leftFibration_inverseImageRestriction_slice`. -/
theorem not_printed_corollary_6_3_5_6 :
    ¬ ∀ (X : SSet.{u + 1}) (_ : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌)
        (π : GeometricMorphism.{u, u + 1}
          (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X),
        IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage →
        ∀ Z : SSet.{u + 1}, IsInfinityTopos.{u, u + 1} Z →
          IsLeftFibration
            (inverseImageRestriction (IsInverseImageFunctor.of_geometricMorphism π) Z) := by
  intro h
  let U : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{u + 1})
  have hU : IsEmpty ((spaces.vertexEquiv U).obj _⦋0⦌) := by
    rw [spaces.vertexEquiv_ofKan]
    exact inferInstanceAs (IsEmpty PEmpty.{u + 1})
  obtain ⟨π, hπ, -⟩ := isInfinityTopos_spaces.{u}.exists_geometricMorphism_slice U
  obtain ⟨Z, hZ, hZ'⟩ := exists_not_isLeftFibration_inverseImageRestriction_slice_of_isEmpty U hU π
  exact hZ' (h _ isInfinityTopos_spaces U π hπ Z hZ)

end

end SliceLeftFibrationCounterexample

end HigherToposTheory
