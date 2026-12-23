module

public import HigherToposTheory.Chapter2.EnrichedCartesianSquares
public import HigherToposTheory.Chapter5.TruncatedMorphisms

import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter1.SliceNerve
import HigherToposTheory.Chapter1.HomotopyCategoryAdjunction
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import HigherToposTheory.Chapter2.OrdinaryNerveRightMapping
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import HigherToposTheory.Chapter6.CechMonomorphism
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-!
# Monomorphisms of coherent nerves

Let `C` be a simplicial category whose mapping objects are Kan complexes and `u : b ⟶ c` a
morphism. If composition with `u` is, for every `a`, the inclusion of a union of connected
components `Map(a, b) ⟶ Map(a, c)`, then `u` is a monomorphism of the coherent nerve of `C`. We
ask for the condition in the form that `Map(a, b) ⟶ Map(a, c)` is both a monomorphism and a Kan
fibration.

The proof compares `C` with its homotopy category `h C` through the functor `p : N(C) ⟶ N(h C)`.
By the condition the squares from `Map(a, b) ⟶ Map(a, c)` to `π₀ Map(a, b) ⟶ π₀ Map(a, c)` are
pullbacks, so the edge `u` is `p`-Cartesian by HTT Proposition 2.4.1.10. Its image is a
monomorphism of the ordinary category `h C`, and a Cartesian lift of a monomorphism is a
monomorphism.

## Main results

- `IsPCartesianEdge.isMonomorphism`: for an inner fibration `p` of ∞-categories, a `p`-Cartesian
  edge over a monomorphism is a monomorphism.
- `isMonomorphism_of_coherentNerveEdgeOfPoint`: monomorphisms of a coherent nerve.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open LeanFormalizations.Quasicategories.SimplicialComponents (ComponentCategory homMk_surjective
  homMk_comp)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Cartesian lifts of monomorphisms -/

private theorem isMonomorphism_iff_isFullyFaithful_restrict {C : SSet.{u}} [C.Quasicategory]
    {c d : C _⦋0⦌} (f : Edge c d) {q : (Δ[1] : SSet.{u}) ⟶ C} {r : (Δ[0] : SSet.{u}) ⟶ C}
    (hq : SSet.yonedaEquiv.symm f.edge = q) (hr : stdSimplex.δ (0 : Fin 2) ≫ q = r) :
    IsMonomorphism f ↔ SimplicialMap.IsFullyFaithful
      (simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) hr) := by
  subst hq
  obtain rfl : SSet.const d = r := by
    rw [← hr]
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact f.tgt_eq.symm
  exact isMonomorphism_iff_isFullyFaithful_overcategoryEdgeToTarget f

private theorem innerFibration_change {K C D : SSet.{u}} (q : K ⟶ C) (p : C ⟶ D)
    [InnerFibration p] {r : K ⟶ D} (h : 𝟙 K ≫ q ≫ p = r) :
    InnerFibration (simplicialOvercategoryChange (r := r) q (𝟙 K) p h) := by
  obtain rfl : q ≫ p = r := by rw [← h, Category.id_comp]
  exact innerFibration_simplicialOvercategoryPostcomp q p

/-- **Cartesian lifts of monomorphisms are monomorphisms.** Let `p : C ⟶ D` be an inner fibration
of quasicategories and `f` a `p`-Cartesian edge. If `p(f)` is a monomorphism, so is `f`. -/
theorem IsPCartesianEdge.isMonomorphism {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {p : C ⟶ D} [InnerFibration p] {c d : C _⦋0⦌} {f : Edge c d}
    (hf : IsPCartesianEdge p (SSet.yonedaEquiv.symm f.edge)) (h : IsMonomorphism (f.map p)) :
    IsMonomorphism f := by
  let q : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm f.edge
  let k : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  have hq : SSet.yonedaEquiv.symm (f.map p).edge = q ≫ p := by
    rw [SSet.yonedaEquiv_symm_comp]
    rfl
  have hff := (isMonomorphism_iff_isFullyFaithful_restrict (f.map p) hq rfl).1 h
  have := innerFibration_change (k ≫ q) p (r := k ≫ q ≫ p)
    (by rw [Category.id_comp, Category.assoc])
  have := quasicategory_simplicialOvercategory (q ≫ p)
  have := quasicategory_simplicialOvercategory (k ≫ q ≫ p)
  have hfst := isFullyFaithful_pullback_fst_of_innerFibration
    (simplicialOvercategoryChange (r := k ≫ q ≫ p) (k ≫ q) (𝟙 Δ[0]) p
      ((Category.id_comp _).trans (Category.assoc _ _ _)))
    (simplicialOvercategoryRestrict (p := q ≫ p) (r := k ≫ q ≫ p) k rfl) hff
  have htriv : trivialKanFibrations (simplicialOvercategoryRelativeComparison k q p) := hf
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  have hcat : SimplicialMap.IsFullyFaithful (simplicialOvercategoryRelativeComparison k q p) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalence_of_rlp_monomorphisms htriv))).1
  rw [isMonomorphism_iff_isFullyFaithful_restrict f rfl rfl]
  have hc := hcat.comp hfst
  rwa [simplicialOvercategoryRelativeComparison_fst] at hc

/-! ### Ordinary nerves -/

private theorem isTruncatedObject_nerve {E : Type u} [SmallCategory E] {Y : E}
    (hY : ∀ Z : E, Subsingleton (Z ⟶ Y)) :
    IsTruncatedObject (C := nerve E) (-1) (nerveEquiv.symm Y) := by
  intro d
  obtain ⟨Z, rfl⟩ : ∃ Z : E, d = nerveEquiv.symm Z :=
    ⟨nerveEquiv d, (nerveEquiv.symm_apply_apply d).symm⟩
  have := rightMappingSpace_kanComplex (C := nerve E) (nerveEquiv.symm Z) (nerveEquiv.symm Y)
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm a
  have hs (n : SimplexCategoryᵒᵖ) : Subsingleton ((ordinaryNerveRightMappingSpace Z Y).obj n) :=
    have : Subsingleton (ULift.{u} (Z ⟶ Y)) := ⟨fun a b ↦
      ULift.down_injective ((hY Z).elim _ _)⟩
    Equiv.subsingleton (β := ULift.{u} (Z ⟶ Y))
      ((ordinaryNerveRightMappingIso Z Y).app n).toEquiv
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨SSet.const (a.app (op ⦋0⦌)
    ⟨stdSimplex.obj₀Equiv.symm 0, by
      rw [mem_boundary_iff_notMem_range]
      exact ⟨1, by
        rintro ⟨i, hi⟩
        exact (Fin.zero_ne_one : (0 : Fin (m + 2)) ≠ 1) hi⟩⟩), ?_⟩
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro t
  exact (hs n).elim _ _

private theorem isMonomorphism_edgeMk {E : Type u} [SmallCategory E] {x y : E} (g : x ⟶ y)
    [Mono g] : IsMonomorphism (nerve.edgeMk g) := by
  refine (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) _).2 ?_
  have key {p : (Δ[0] : SSet.{u}) ⟶ nerve E}
      (hp : nervePoint y = p)
      (v : (simplicialOvercategory p) _⦋0⦌)
      (hv : (simplicialOvercategoryVertexEquiv p v).val =
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (nerve.edgeMk g).edge) :
      IsTruncatedObject (-1) v := by
    subst hp
    have : (simplicialOvercategory (nervePoint y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    refine (isTruncatedObject_iff_of_categoricalEquivalence (k := -1)
      (categoricalEquivalences.of_isIso (nerveOvercategoryIso E y).hom) v).1 ?_
    let Y : Over y := nerveEquiv ((nerveOvercategoryIso E y).hom.app (op ⦋0⦌) v)
    have hY : (nerveOvercategoryIso E y).hom.app (op ⦋0⦌) v = nerveEquiv.symm Y :=
      (nerveEquiv.symm_apply_apply _).symm
    rw [hY]
    have hj : joinedArrowsEquiv E 0 (simplicialOvercategorySimplexEquiv (nervePoint y) ⦋0⦌ v).val =
        ComposableArrows.mk₁ g := by
      have hv' : (simplicialOvercategorySimplexEquiv (nervePoint y) ⦋0⦌ v).val =
          (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (nerve.edgeMk g).edge := by
        rw [← hv, simplicialOvercategoryVertexEquiv_apply_val,
          simplicialOvercategoryHomEquiv_stdSimplex]
        exact congrArg (fun w ↦ (simplicialOvercategorySimplexEquiv (nervePoint y) ⦋0⦌ w).val)
          (SSet.yonedaEquiv.apply_symm_apply v).symm
      rw [hv']
      change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        ((simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (nerve.edgeMk g).edge) ≫ 𝟙 _) = _
      rw [Category.comp_id, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
      rfl
    have hm : Mono Y.hom := by
      have aux (J : ComposableArrows E 1) (hJ : J = ComposableArrows.mk₁ g)
          (h : (appendLast 0 ⋙ J).obj WithTerminal.star = y) :
          Mono ((sliceFromTerminating (appendLast 0 ⋙ J) h).obj 0).hom := by
        subst hJ
        change Mono (g ≫ 𝟙 y)
        infer_instance
      exact aux _ hj _
    exact isTruncatedObject_nerve fun Z ↦ ⟨fun a b ↦ by
      apply Over.OverMorphism.ext
      rw [← cancel_mono Y.hom, Over.w, Over.w]⟩
  exact key (SSet.yonedaEquiv_symm_zero _) _
    (simplicialOvercategoryVertexEquiv_overcategoryVertex _)

/-! ### Maps to constant simplicial sets -/

/-- All simplicial operators between two degrees agree, as in a constant simplicial set. -/
private def IsConstantSSet (T : SSet.{u}) : Prop :=
  ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (a b : m ⟶ n) (t : T.obj m), T.map a t = T.map b t

private theorem IsConstantSSet.injective {T : SSet.{u}} (hT : IsConstantSSet T) {n : ℕ}
    (i : ⦋0⦌ ⟶ ⦋n⦌) : Function.Injective (T.map i.op) := by
  intro t t' h
  have key (s : T.obj (op ⦋n⦌)) : T.map (⦋n⦌.const ⦋0⦌ 0).op (T.map i.op s) = s := by
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, hT _ (𝟙 _),
      CategoryTheory.Functor.map_id]
    rfl
  rw [← key t, h, key]

/-- Every map from a Kan complex to a constant simplicial set is a Kan fibration. -/
private theorem fibration_of_isConstantSSet {X T : SSet.{u}} [X.KanComplex]
    (hT : IsConstantSSet T) (g : X ⟶ T) : HomotopicalAlgebra.Fibration g := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {top bottom} sq ↦ ?_⟩
  obtain ⟨l, hl⟩ := KanComplex.hornFilling top
  refine CommSq.HasLift.mk' ⟨l, hl.symm, ?_⟩
  let v : (Δ[0] : SSet.{u}) ⟶ Λ[n + 1, i] := SSet.const (horn.distinguishedVertex i)
  have hv : v ≫ Λ[n + 1, i].ι = stdSimplex.map (⦋0⦌.const ⦋n + 1⦌ i) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rfl
  apply SSet.yonedaEquiv.injective
  apply hT.injective (⦋0⦌.const ⦋n + 1⦌ i)
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality, ← hv, Category.assoc,
    Category.assoc, ← sq.w, ← Category.assoc Λ[n + 1, i].ι, ← hl]

private theorem exists_lift_of_anodyne {X Y A : SSet.{u}} (j : X ⟶ Y)
    [HomotopicalAlgebra.Fibration j] {i : (Δ[0] : SSet.{u}) ⟶ A} (hi : anodyneExtensions i)
    (y : A ⟶ Y) (x : X _⦋0⦌) (h : i ≫ y = SSet.const (j.app (op ⦋0⦌) x)) :
    ∃ l : A ⟶ X, l ≫ j = y ∧ i ≫ l = SSet.const x := by
  have : HasLiftingProperty i j := hi j ((HomotopicalAlgebra.fibration_iff j).1 inferInstance)
  have sq : CommSq (SSet.const x) i j y := ⟨by rw [SSet.const_comp, h]⟩
  exact ⟨sq.lift, sq.fac_right, sq.fac_left⟩

private theorem anodyneExtensions_last (n : ℕ) : anodyneExtensions
    (stdSimplex.map (⦋0⦌.const ⦋n⦌ (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) := by
  refine LeanFormalizations.Quasicategories.rightAnodyneExtensions_le_anodyneExtensions _ ?_
  have h := (isRightAnodyne_iff_rightAnodyneExtensions _).1
    (isRightAnodyne_const_stdSimplex_last.{u} n)
  convert h using 1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- The inclusion of a union of components gives a pullback square of component maps. -/
private theorem isPullback_of_components {X Y S T : SSet.{u}} (j : X ⟶ Y) [Mono j]
    [HomotopicalAlgebra.Fibration j] (hS : IsConstantSSet S)
    {gX : X ⟶ S} {gY : Y ⟶ T} {b : S ⟶ T} (w : j ≫ gY = gX ≫ b)
    (hsurj : ∀ s : S _⦋0⦌, ∃ x, gX.app (op ⦋0⦌) x = s)
    (hinj : ∀ y y' : Y _⦋0⦌, gY.app (op ⦋0⦌) y = gY.app (op ⦋0⦌) y' → π₀.mk y = π₀.mk y') :
    IsPullback j gX gY b := by
  have hedge {Z : SSet.{u}} (hZ : IsConstantSSet Z) {z z' : Z _⦋0⦌} (e : Edge z z') : z = z' :=
    e.src_eq.symm.trans ((hZ _ _ _).trans e.tgt_eq)
  have h₁ {Z : SSet.{u}} {z z' : Z _⦋0⦌} (e : Edge z z') :
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const z := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact e.src_eq
  have h₀ {Z : SSet.{u}} {z z' : Z _⦋0⦌} (e : Edge z z') :
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const z' := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact e.tgt_eq
  have ha₁ : anodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
      LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint
  have ha₀ : anodyneExtensions (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    convert anodyneExtensions_last.{u} 1 using 1
    rw [CosimplicialObject.δ, SimplexCategory.δ_zero_eq_const]
    rfl
  -- the ends of a path in `X`
  have ends (l : (Δ[1] : SSet.{u}) ⟶ X) {x x' : X _⦋0⦌}
      (hx : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const x)
      (hx' : stdSimplex.δ (0 : Fin 2) ≫ l = SSet.const x') :
      gX.app (op ⦋0⦌) x = gX.app (op ⦋0⦌) x' := by
    refine hedge hS ((Edge.mk (SSet.yonedaEquiv l) ?_ ?_).map gX)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hx, SSet.yonedaEquiv_const]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hx', SSet.yonedaEquiv_const]
  have hconst {Z : SSet.{u}} (l : (Δ[0] : SSet.{u}) ⟶ Z) : l = SSet.const (SSet.yonedaEquiv l) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  -- the vertices of `Y` which lift to a vertex of `X` over `s` form a union of components
  have hlift (s : S _⦋0⦌) (y y' : Y _⦋0⦌) (hy : π₀.mk y = π₀.mk y') :
      (∃ x, j.app (op ⦋0⦌) x = y ∧ gX.app (op ⦋0⦌) x = s) ↔
        ∃ x, j.app (op ⦋0⦌) x = y' ∧ gX.app (op ⦋0⦌) x = s := by
    rw [π₀.mk_eq_mk_iff] at hy
    induction hy with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    | rel y y' h =>
      obtain ⟨e⟩ := h
      constructor
      · rintro ⟨x, rfl, hx⟩
        obtain ⟨l, hl, hl₁⟩ := exists_lift_of_anodyne j ha₁ _ x (h₁ e)
        refine ⟨SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ l), ?_,
          (ends l hl₁ (hconst _)).symm.trans hx⟩
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hl, h₀, SSet.yonedaEquiv_const]
      · rintro ⟨x, rfl, hx⟩
        obtain ⟨l, hl, hl₀⟩ := exists_lift_of_anodyne j ha₀ _ x (h₀ e)
        refine ⟨SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ l), ?_,
          (ends l (hconst _) hl₀).trans hx⟩
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hl, h₁, SSet.yonedaEquiv_const]
  refine IsPullback.of_forall_isPullback_app fun ⟨⟨n⟩⟩ ↦
    (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact congr_app w _
  · intro x x' h
    exact (mono_iff_injective (j.app (op ⦋n⦌))).1 inferInstance h.1
  · intro y s hys
    let i := ⦋0⦌.const ⦋n⦌ (Fin.last n)
    obtain ⟨x₀, hx₀⟩ := hsurj (S.map i.op s)
    have hy : gY.app (op ⦋0⦌) (j.app (op ⦋0⦌) x₀) = gY.app (op ⦋0⦌) (Y.map i.op y) := by
      have e₁ := ConcreteCategory.congr_hom (congr_app w (op ⦋0⦌)) x₀
      have e₂ := NatTrans.naturality_apply gY i.op y
      have e₃ := NatTrans.naturality_apply b i.op s
      refine e₁.trans (Eq.trans ?_ e₂.symm)
      refine (congrArg (b.app (op ⦋0⦌)) hx₀).trans (e₃.trans ?_)
      exact congrArg (T.map i.op) hys.symm
    obtain ⟨x₁, hx₁, hs₁⟩ := (hlift _ _ _ (hinj _ _ hy)).1 ⟨x₀, rfl, hx₀⟩
    obtain ⟨l, hl, hl₁⟩ := exists_lift_of_anodyne j (anodyneExtensions_last n)
      (SSet.yonedaEquiv.symm y) x₁ (by
        apply SSet.yonedaEquiv.injective
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, SSet.yonedaEquiv_const, hx₁])
    refine ⟨SSet.yonedaEquiv l, ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]
    · apply hS.injective i
      rw [← hs₁, ← NatTrans.naturality_apply, SSet.yonedaEquiv_naturality, hl₁,
        SSet.yonedaEquiv_const]

/-! ### Coherent nerves -/

private theorem isConstantSSet_discreteSimplicialHom {D : Cat.{u, u}}
    (x y : discreteSimplicialCategory D) : IsConstantSSet (x ⟶[SSet.{u}] y) := fun _ _ a b t ↦
  (discreteSimplicialHom_restrict a t).trans (discreteSimplicialHom_restrict b t).symm

private theorem kanComplex_discreteSimplicialHom {D : Cat.{u, u}}
    (x y : discreteSimplicialCategory D) : (x ⟶[SSet.{u}] y).KanComplex := by
  let A := (show D from x) ⟶ (show D from y)
  let X : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj A
  let e : (x ⟶[SSet.{u}] y) ≅ X := NatIso.ofComponents (fun _ ↦ Iso.refl A) (by
    intro d e k
    apply ConcreteCategory.hom_ext
    intro f
    exact discreteSimplicialHom_restrict k f)
  let : X.KanComplex := kanComplex_const A
  let : HomotopicalAlgebra.Fibration e.hom := (HomotopicalAlgebra.fibration_iff _).2
    ((HomotopicalAlgebra.fibrations SSet.{u}).of_isIso _)
  exact HomotopicalAlgebra.isFibrant_of_fibration e.hom

private theorem isMonomorphism_of_edge_eq {E : Type u} [SmallCategory E] {b c : E}
    (g : b ⟶ c) [Mono g]
    {x y : (nerve E) _⦋0⦌} (f : Edge x y) (hf : f.edge = ComposableArrows.mk₁ g) :
    IsMonomorphism f := by
  obtain rfl : x = nerveEquiv.symm b :=
    f.src_eq.symm.trans ((congrArg _ hf).trans (nerve.edgeMk g).src_eq)
  obtain rfl : y = nerveEquiv.symm c :=
    f.tgt_eq.symm.trans ((congrArg _ hf).trans (nerve.edgeMk g).tgt_eq)
  obtain rfl : f = nerve.edgeMk g := Edge.ext hf
  exact isMonomorphism_edgeMk g

private theorem coherentNerveEdge_discrete {E : Type u} [SmallCategory E] {b c : E} (g : b ⟶ c)
    (f : CoherentNerveEdge (C := discreteSimplicialCategory (Cat.of E)) b c)
    (hf : coherentNerveEdgeEquiv (C := discreteSimplicialCategory (Cat.of E)) b c f = g) :
    SSet.yonedaEquiv f.val = discreteNerveChain (ComposableArrows.mk₁ g) := by
  have h : ∃ h, coherentNerveEdgeEquiv (C := discreteSimplicialCategory (Cat.of E)) b c
      ⟨SSet.yonedaEquiv.symm (discreteNerveChain (ComposableArrows.mk₁ g)), h⟩ = g := by
    refine ⟨?_, ?_⟩
    · have h := (SSet.yonedaEquiv (n := ⦋1⦌)
        (X := simplicialNerveFunctor.obj (discreteSimplicialCategory (Cat.of E)))).apply_symm_apply
        (discreteNerveChain (ComposableArrows.mk₁ g))
      exact ⟨(coherentNerveEdge_source _).trans (congrArg (fun G ↦ G.obj coherentIntervalSource) h),
        (coherentNerveEdge_target _).trans (congrArg (fun G ↦ G.obj coherentIntervalTarget) h)⟩
    · refine (coherentNerveEdgeEquiv_apply _).trans ?_
      have aux (G : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ discreteSimplicialCategory (Cat.of E))
          (hG : G = discreteNerveChain (ComposableArrows.mk₁ g))
          (hx : G.obj coherentIntervalSource = b) (hy : G.obj coherentIntervalTarget = c) :
          SSet.unitHomEquiv ((show discreteSimplicialCategory (Cat.of E) from b) ⟶[SSet.{u}] c)
            (coherentIntervalPathIso.hom ≫ homMap G hx hy) = g := by
        subst hG
        have h := discreteNerveChain_map (ComposableArrows.mk₁ g) coherentIntervalSource
          coherentIntervalTarget (op ⦋0⦌) (coherentIntervalPathIso.hom.app (op ⦋0⦌) PUnit.unit)
        exact h
      exact aux _ (Equiv.apply_symm_apply _ _) _ _
  obtain ⟨h, h'⟩ := h
  have := (coherentNerveEdgeEquiv (C := discreteSimplicialCategory (Cat.of E)) b c).injective
    (hf.trans h'.symm)
  rw [this]
  exact SSet.yonedaEquiv.apply_symm_apply _

/-- **Monomorphisms of a coherent nerve.** Let `C` be a simplicial category whose mapping objects
are Kan complexes and `u : b → c` a morphism of `C`. If for all `a` composition with `u` is both a
monomorphism and a Kan fibration `Map(a, b) → Map(a, c)`, that is, the inclusion of a union of
connected components, then `u` is a monomorphism of the coherent nerve of `C`. -/
theorem isMonomorphism_of_coherentNerveEdgeOfPoint {C : SmallSimplicialCategory.{u}}
    [(simplicialNerveFunctor.obj C).Quasicategory]
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) (hmono : ∀ a : C, Mono (enrichedHomPostcompose a u))
    (hfib : ∀ a : C, HomotopicalAlgebra.Fibration (enrichedHomPostcompose a u))
    {x y : (simplicialNerveFunctor.obj C) _⦋0⦌} (e : Edge x y)
    (he : SSet.yonedaEquiv.symm e.edge = (coherentNerveEdgeOfPoint u).val) :
    IsMonomorphism e := by
  let E : Cat.{u, u} := Cat.of (ComponentCategory.{u} C)
  let F : C ⟶ discreteSimplicialCategory E := componentsToDiscreteSimplicial (𝟭 _)
  have hF (x y : C) : HomotopicalAlgebra.Fibration (F.map x y) :=
    have := hC x y
    fibration_of_isConstantSSet (isConstantSSet_discreteSimplicialHom _ _) _
  obtain ⟨-, hN', hp⟩ := simplicialNerveMap_innerFibration_between_quasicategories F hC
    kanComplex_discreteSimplicialHom hF
  have hval {x y : C} (v : (x ⟶[SSet.{u}] y) _⦋0⦌) :
      (F.map x y).app (op ⦋0⦌) v = π₀.mk v := by
    change π₀.mk ((x ⟶[SSet.{u}] y).map (⦋0⦌.const ⦋0⦌ 0).op v) = π₀.mk v
    rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  have hpb (a : C) : IsPullback (enrichedHomPostcompose a u) (F.map a b) (F.map a c)
      (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)) := by
    have := hmono a
    have := hfib a
    refine isPullback_of_components _ (isConstantSSet_discreteSimplicialHom _ _)
      (enrichedHomPostcompose_commSq F a u).w ?_ ?_
    · intro s
      obtain ⟨v, hv⟩ := π₀.mk_surjective s
      exact ⟨v, (hval v).trans hv⟩
    · intro v w h
      exact (hval v).symm.trans (h.trans (hval w))
  have hcart : IsPCartesianEdge (simplicialNerveFunctor.map F) (SSet.yonedaEquiv.symm e.edge) := by
    rw [he]
    refine (isPCartesianEdge_coherentNerveEdgeOfPoint_iff F hC kanComplex_discreteSimplicialHom
      hF u).2 fun a ↦ ?_
    have := hF a c
    exact isHomotopyCartesian_of_isPullback (hpb a)
  refine hcart.isMonomorphism ?_
  -- the image of `u` in the homotopy category is a monomorphism
  let u₀ : (b ⟶[SSet.{u}] c) _⦋0⦌ := SSet.unitHomEquiv _ u
  let g : SimplicialComponents.of.{u} b ⟶ SimplicialComponents.of.{u} c :=
    SimplicialComponents.homMk u₀
  have hinj {a : C} (p q : (a ⟶[SSet.{u}] b) _⦋0⦌)
      (h : π₀.mk ((enrichedHomPostcompose a u).app (op ⦋0⦌) p) =
        π₀.mk ((enrichedHomPostcompose a u).app (op ⦋0⦌) q)) : π₀.mk p = π₀.mk q := by
    have h' : (F.map a c).app (op ⦋0⦌) ((enrichedHomPostcompose a u).app (op ⦋0⦌) p) =
        (F.map a c).app (op ⦋0⦌) ((enrichedHomPostcompose a u).app (op ⦋0⦌) q) :=
      (hval _).trans (h.trans (hval _).symm)
    have hq := ConcreteCategory.congr_hom (congr_app (hpb a).w (op ⦋0⦌)) q
    obtain ⟨r, hr, hr'⟩ := ((Types.isPullback_iff _ _ _ _).1 ((hpb a).app (op ⦋0⦌))).2.2 _ _
      (h'.trans hq)
    have := hmono a
    obtain rfl := (mono_iff_injective ((enrichedHomPostcompose a u).app (op ⦋0⦌))).1 inferInstance
      hr
    exact (hval r).symm.trans (hr'.trans (hval q))
  have hpost {a : C} (r : (a ⟶[SSet.{u}] b) _⦋0⦌) : (enrichedHomPostcompose a u).app (op ⦋0⦌) r =
      (eComp SSet.{u} a b c).app (op ⦋0⦌) (r, u₀) := by
    rw [enrichedHomPostcompose_formula]
    rfl
  have hg : Mono g := by
    refine ⟨fun {a} p q hpq ↦ ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a' : C, a = SimplicialComponents.of.{u} a' :=
      ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := homMk_surjective (C := C) a b p
    obtain ⟨q, rfl⟩ := homMk_surjective (C := C) a b q
    replace hpq := (homMk_comp p u₀).symm.trans (hpq.trans (homMk_comp q u₀))
    exact hinj p q ((congrArg π₀.mk (hpost p)).trans (hpq.trans (congrArg π₀.mk (hpost q)).symm))
  let q : simplicialNerveFunctor.obj (discreteSimplicialCategory E) ⟶ nerve E :=
    (discreteSimplicialNerveIso E).inv
  have : InnerFibration q := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  refine IsPCartesianEdge.isMonomorphism (p := q) (isCartesianEdge_of_isIso q _) ?_
  refine isMonomorphism_of_edge_eq g _ ?_
  have h₁ : (e.map (simplicialNerveFunctor.map F)).edge =
      discreteNerveChain (ComposableArrows.mk₁ g) := by
    rw [← coherentNerveEdge_discrete g ((coherentNerveEdgeOfPoint u).map F) (by
      refine (coherentNerveEdgeEquiv_naturality F _).trans ?_
      rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]
      exact hval u₀)]
    change _ = SSet.yonedaEquiv ((coherentNerveEdgeOfPoint u).val ≫ simplicialNerveFunctor.map F)
    rw [← he, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  change q.app (op ⦋1⦌) (e.map (simplicialNerveFunctor.map F)).edge = _
  rw [h₁]
  have h₂ := ConcreteCategory.congr_hom
    (congr_app (discreteSimplicialNerveIso E).hom_inv_id (op ⦋1⦌)) (ComposableArrows.mk₁ g)
  rw [discreteSimplicialNerveIso_hom] at h₂
  exact h₂

end

end HigherToposTheory
