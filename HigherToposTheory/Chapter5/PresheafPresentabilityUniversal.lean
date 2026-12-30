module

public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
public import HigherToposTheory.Chapter5.PresheafLimitsColimits
public import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
public import HigherToposTheory.Chapter5.CompletelyCompactSpaces
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
import all HigherToposTheory.Chapter6.SlicePresentability
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.CardinalSmallness

/-!
# Presentability and universal property of presheaf ∞-categories

[HTT Remark 5.5.3.7, April 9, 2017, printed p. 468](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=486):

> Let `S` be a (small) simplicial set. It follows from Example 5.4.2.7 and Corollary 5.1.2.4
> that `𝒫(S)` is a presentable ∞-category. Moreover, Theorem 5.1.5.6 has a natural interpretation
> in the language of presentable ∞-categories: informally speaking, it asserts that the
> construction `S ↦ 𝒫(S)` is left adjoint to the inclusion functor from presentable ∞-categories
> to all ∞-categories.

## Contents

1. **Presentability of presheaf ∞-categories**:
   For every small simplicial set `S : SSet.{u}`, `printedPresheaves S` is locally `u`-small
   (HTT Example 5.4.1.8), admits all `u`-small limits and colimits (HTT Corollary 5.1.2.4),
   is `κ`-accessible for every `u`-small regular cardinal `κ` — in particular `ω`-accessible /
   compactly generated at `κ = ℵ₀` — via HTT Lemma 5.1.5.3, Corollary 4.2.3.10/11, and
   Corollary 5.3.4.15, and is therefore presentable (`IsPresentableQuasicategory`). For the
   lifted presheaf quasicategory `PresheafAmbient.presheaves.{u, w} S` in every ambient universe
   `max (u + 1) w`, local `u`-smallness, `u`-small colimits, `κ`-accessibility, and presentability
   hold (small limits are proved here only for `printedPresheaves S`), and specializing `S = Δ[0]`
   yields presentability of `spaces.{u}`.
2. **Universal property for presentable targets (HTT Theorem 5.1.5.6)**:
   For any presentable target ∞-category `D`, precomposition with the Yoneda embedding
   induces a categorical equivalence `Fun^L(𝒫(S), D) ⟶ Fun(S, D)`, with contractible Kan
   extension spaces and existence and uniqueness up to homotopy of small-colimit-preserving
   extensions.
3. **Homotopy-category left-adjoint interpretation**:
   On homotopy classes of functors, precomposition with the Yoneda embedding yields a canonical
   bijection `ColimitPreservingHomotopyClass (𝒫(S)) D ≃ FunctorHomotopyClass (L(S)) D`,
   natural in both `S` (along the colimit-preserving presheaf pushforward `𝒫(f)`) and `D`
   (along any small-colimit-preserving functor `G : D ⟶ D'`), exhibiting `S ↦ 𝒫(S)` as a
   relative left adjoint on homotopy categories to the forgetful functor from presentable
   ∞-categories to all ∞-categories.

## Scope note

`IsPresentableQuasicategory` uses the compact-generation characterization of accessibility (HTT
Proposition 5.4.2.2(3)). The statements with the literal HTT Definition 5.4.2.1 (`Ind_κ`
accessibility) are in `HigherToposTheory.Chapter6.LiteralPresentability`. The adjunction as a
statement about functors of ∞-categories into `Pr^L` (HTT Definition 5.5.3.1) is not proved here.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Cardinal Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.PresheafPresentabilityUniversal

noncomputable section

/-! ### Section 1: Local smallness, small limits/colimits, and complete compactness -/

/-- **HTT Corollary 5.1.2.4** (colimit clause) packaged as `PresheafAmbient.AdmitsSmallColimits`
for `printedPresheaves S`. -/
theorem admitsSmallColimits_printedPresheaves (S : SSet.{u}) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (printedPresheaves S) :=
  fun {_} _ d ↦ (exists_limitAndColimitDiagrams_presheaves d).2

/-- **HTT Corollary 5.1.2.4** (limit clause) for `printedPresheaves S`. -/
theorem admitsSmallLimits_printedPresheaves (S : SSet.{u}) {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (d : K ⟶ printedPresheaves S) :
    ∃ c : simplicialLeftCone K ⟶ printedPresheaves S,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c :=
  (exists_limitAndColimitDiagrams_presheaves d).1

/-- **HTT Example 5.4.1.8** packaged as `IsLocallySmallQuasicategory` for `printedPresheaves S`. -/
theorem isLocallySmallQuasicategory_printedPresheaves (S : SSet.{u}) :
    IsLocallySmallQuasicategory.{u, u + 1} (printedPresheaves S) :=
  locallySmall_printedPresheaves S

/-- For every small regular cardinal `κ`, `printedPresheaves S` admits all `u`-small `κ`-filtered
colimits. -/
theorem hasSmallKappaFilteredColimits_printedPresheaves (S : SSet.{u})
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u + 1, u, u} (printedPresheaves S) κ :=
  ⟨inferInstance, hκ, fun _ d ↦ admitsSmallColimits_printedPresheaves S d⟩

/-- Helper: covariant zigzag between fixed-source arrows and the vertex undercategory. -/
private theorem fixedSource_zigzag_pointUnder_local {C : SSet.{v}} [C.Quasicategory]
    (x : C _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (fixedSourceArrowsTarget x))
      (Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))) := by
  let f : Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)) ⟶
      Over.mk (fixedSourceArrowsTarget x) :=
    Over.homMk (undercategoryToFixedSource rfl) (undercategoryToFixedSource_projection rfl)
  have hf : categoricalEquivalences f.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso (simplicialUndercategoryIsoShared
      (SSet.const (X := Δ[0]) x)).hom)
    (categoricalEquivalences_pointUndercategoryToFixedSourceArrows x)
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))
  have hq := leftFibrations_fixedSourceArrowsTarget x
  exact Relation.EqvGen.symm _ _
    (LeftFibrationCovariantZigzag.of_vertexFibres f hp hq fun v ↦
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (core_fiber_comparison_homotopyEquivalence hp hq f.left f.w v hf))

/-- Every completely compact object in a quasicategory admitting small `κ`-filtered colimits
is `κ`-compact. -/
theorem isKappaCompactObject_of_isCompletelyCompact {C : SSet.{v}} {κ : Cardinal.{w}}
    (hCol : HasSmallKappaFilteredColimits.{v, w, u} C κ) {x : C _⦋0⦌}
    (hx : IsCompletelyCompact.{u, v} x) :
    IsKappaCompactObject.{v, w, u} κ x := by
  let : C.Quasicategory := hCol.quasicategory
  refine (isKappaCompactObject_iff_geometric x).2 ⟨hCol, fun {K} _ _ c hc ↦ ?_⟩
  have hPull := (compactPullbackZigzag (fixedSource_zigzag_pointUnder_local x) c).geometric_restriction_iff
    (simplicialRightConeDiagram.app K)
  exact hPull.1 (hx c hc)

/-- Every representable presheaf `printedYonedaVertex a` is `κ`-compact in `printedPresheaves S`
for every `u`-small regular cardinal `κ`. -/
theorem isKappaCompactObject_printedYonedaVertex (S : SSet.{u}) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (a : S _⦋0⦌) :
    IsKappaCompactObject.{u + 1, u, u} κ (printedYonedaVertex a) :=
  isKappaCompactObject_of_isCompletelyCompact
    (hasSmallKappaFilteredColimits_printedPresheaves S hκ)
    (isCompletelyCompact_printedYonedaVertex a)

/-! ### Section 2: `κ`-accessibility and presentability of `printedPresheaves S` -/

/-- A small simplicial set model whose simplices in each degree are a subset of `κ.out`.
This type lives in universe `u` for `κ : Cardinal.{u}`. -/
private structure RawBoundedSSet (κ : Cardinal.{u}) where
  obj : SimplexCategoryᵒᵖ → Set κ.out
  map : ∀ {d₁ d₂ : SimplexCategoryᵒᵖ}, (d₁ ⟶ d₂) → obj d₁ → obj d₂
  map_id : ∀ d (x : obj d), map (𝟙 d) x = x
  map_comp : ∀ {d₁ d₂ d₃ : SimplexCategoryᵒᵖ} (f : d₁ ⟶ d₂) (g : d₂ ⟶ d₃) (x : obj d₁),
    map (f ≫ g) x = map g (map f x)

private def RawBoundedSSet.toSSet {κ : Cardinal.{u}} (M : RawBoundedSSet κ) : SSet.{u} where
  obj d := M.obj d
  map f := TypeCat.ofHom (M.map f)
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro x
    exact M.map_id d x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact M.map_comp f g x

private theorem hasCardinalLT_obj_of_nonDegenerate {L : SSet.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hL : HasCardinalLT L.N κ) (d : SimplexCategoryᵒᵖ) :
    HasCardinalLT (L.obj d) κ := by
  let n := d.unop.len
  let T (s : L.N) := ULift.{u} (⦋n⦌ ⟶ ⦋s.dim⦌)
  have hT (s : L.N) : Cardinal.mk (T s) < κ := by
    have hFin : Finite (T s) := Finite.of_equiv _ Equiv.ulift.symm
    exact (Cardinal.lt_aleph0_of_finite (T s)).trans_le hκ.aleph0_le
  have hL' : Cardinal.mk L.N < κ := by simpa [HasCardinalLT] using hL
  have hSig : HasCardinalLT (Σ s : L.N, T s) κ := by
    rw [HasCardinalLT, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_sigma]
    exact Cardinal.sum_lt_of_isRegular hκ hL' hT
  let cover : (Σ s : L.N, T s) → L _⦋n⦌ := fun ⟨s, f⟩ ↦ L.map f.down.op s.simplex
  have hSurj : Function.Surjective cover := by
    intro x
    obtain ⟨m, f, _, y, hy⟩ := L.exists_nonDegenerate x
    exact ⟨⟨SSet.N.mk y.1 y.2, ULift.up f⟩, hy.symm⟩
  have hLT : HasCardinalLT (L _⦋n⦌) κ := hSig.of_surjective cover hSurj
  cases d with | op d =>
    cases d with | mk m =>
      exact hLT

private theorem exists_iso_rawBoundedSSet {L : SSet.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hL : HasCardinalLT L.N κ) :
    ∃ M : RawBoundedSSet κ, Nonempty (L ≅ M.toSSet) := by
  have hEmb (d : SimplexCategoryᵒᵖ) : Nonempty (L.obj d ↪ κ.out) := by
    have h1 : Cardinal.mk (L.obj d) < κ := by
      simpa [HasCardinalLT] using hasCardinalLT_obj_of_nonDegenerate hκ hL d
    have h2 : Cardinal.mk (L.obj d) ≤ Cardinal.mk κ.out := by
      rw [Cardinal.mk_out]
      exact h1.le
    exact (Cardinal.le_def (L.obj d) κ.out).1 h2
  let emb (d : SimplexCategoryᵒᵖ) : L.obj d ↪ κ.out := Classical.choice (hEmb d)
  let e (d : SimplexCategoryᵒᵖ) : L.obj d ≃ Set.range (emb d) :=
    Equiv.ofInjective (emb d) (emb d).injective
  let M : RawBoundedSSet κ :=
    { obj := fun d ↦ Set.range (emb d)
      map := fun {d₁ d₂} f x ↦ e d₂ (L.map f ((e d₁).symm x))
      map_id := fun d x ↦ by
        simp only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, Equiv.apply_symm_apply]
      map_comp := fun f g x ↦ by
        simp only [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, Equiv.symm_apply_apply] }
  refine ⟨M, ⟨NatIso.ofComponents (fun d ↦ (e d).toIso) ?_⟩⟩
  intro d₁ d₂ f
  apply ConcreteCategory.hom_ext
  intro x
  change e d₂ (L.map f x) = e d₂ (L.map f ((e d₁).symm (e d₁ x)))
  rw [Equiv.symm_apply_apply]

/-- Equivalence of nondegenerate simplices under `SSet.uliftFunctor`. -/
private def uliftNonDegenerateEquiv (L : SSet.{u}) :
    ((SSet.uliftFunctor.{v, u}).obj L).N ≃ L.N where
  toFun s := SSet.N.mk s.simplex.down (by
    intro hdeg
    rcases hdeg with ⟨m, f, hf, y, hy⟩
    exact s.nonDegenerate ⟨m, f, hf, ULift.up y, congrArg ULift.up hy⟩)
  invFun s := SSet.N.mk (ULift.up s.simplex) (by
    intro hdeg
    rcases hdeg with ⟨m, f, hf, y, hy⟩
    exact s.nonDegenerate ⟨m, f, hf, y.down, congrArg ULift.down hy⟩)
  left_inv s := (SSet.N.ext_iff _ _).2 rfl
  right_inv s := (SSet.N.ext_iff _ _).2 rfl

private theorem hasCardinalLT_ulift_nonDegenerate {L : SSet.{u}} {κ : Cardinal.{u}}
    (hL : HasCardinalLT L.N κ) :
    HasCardinalLT ((SSet.uliftFunctor.{v, u}).obj L).N κ :=
  hL.of_injective (uliftNonDegenerateEquiv L) (uliftNonDegenerateEquiv L).injective

/-- Lift a subcomplex `A : K.Subcomplex` along `SSet.uliftFunctor.{v, u}`. -/
private def uliftSubcomplex {K : SSet.{u}} (A : K.Subcomplex) :
    ((SSet.uliftFunctor.{v, u}).obj K).Subcomplex where
  obj d := { x | x.down ∈ A.obj d }
  map f _ hx := A.map f hx

/-- The lifted subcomplex is isomorphic to the universe lift of the original subcomplex. -/
private def uliftSubcomplexIso {K : SSet.{u}} (A : K.Subcomplex) :
    (SSet.uliftFunctor.{v, u}).obj (A : SSet.{u}) ≅ (uliftSubcomplex.{u, v} A : SSet.{max u v}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

private theorem uliftSubcomplexIso_ι {K : SSet.{u}} (A : K.Subcomplex) :
    (uliftSubcomplexIso.{u, v} A).hom ≫ (uliftSubcomplex.{u, v} A).ι =
      (SSet.uliftFunctor.{v, u}).map A.ι := rfl

private theorem uliftSubcomplex_mono {K : SSet.{u}} {A B : K.Subcomplex} (h : A ≤ B) :
    uliftSubcomplex.{u, v} A ≤ uliftSubcomplex.{u, v} B :=
  fun d _ hx ↦ h d hx

private theorem uliftSubcomplex_iSup_eq_top {K : SSet.{u}} {ι : Type u}
    (A : ι → K.Subcomplex) (hTop : (⨆ i, A i) = ⊤) :
    (⨆ i : ULift.{v} ι, uliftSubcomplex.{u, v} (A i.down)) = ⊤ := by
  apply top_unique
  intro d x _
  have hx : x.down ∈ (⨆ i, A i).obj d := by
    rw [hTop]
    trivial
  rw [Subfunctor.iSup_obj] at hx ⊢
  rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
  exact Set.mem_iUnion.2 ⟨ULift.up i, hi⟩

/-- Transport `IsKappaFiltered` across a poset order isomorphism on nerves. -/
private theorem isKappaFiltered_nerve_ulift {I : Type u} [PartialOrder I] {κ : Cardinal.{u}}
    (hI : IsKappaFiltered (nerve I) κ) :
    IsKappaFiltered (nerve (ULift.{v} I)) κ := by
  let L := SSet.uliftFunctor.{v, u}
  let e : L.obj (nerve I) ≅ nerve (ULift.{v} I) :=
    NatIso.ofComponents (fun d ↦ Equiv.toIso
      { toFun := fun x ↦
          { obj := fun i ↦ ULift.up (x.down.obj i)
            map := fun f ↦
              let hle : x.down.obj _ ≤ x.down.obj _ := leOfHom (x.down.map f)
              homOfLE (show ULift.up _ ≤ ULift.up _ from hle)
            map_id := fun _ ↦ Subsingleton.elim _ _
            map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
        invFun := fun x ↦ ULift.up
          { obj := fun i ↦ (x.obj i).down
            map := fun f ↦
              let hle : x.obj _ ≤ x.obj _ := leOfHom (x.map f)
              homOfLE (show (x.obj _).down ≤ (x.obj _).down from hle)
            map_id := fun _ ↦ Subsingleton.elim _ _
            map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
        left_inv := fun ⟨x⟩ ↦ by
          apply ULift.ext
          exact ComposableArrows.ext (fun _ ↦ rfl) (by intros; exact Subsingleton.elim _ _)
        right_inv := fun x ↦
          ComposableArrows.ext (fun _ ↦ rfl) (by intros; exact Subsingleton.elim _ _) })
      (fun f ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨x⟩
        exact ComposableArrows.ext (fun _ ↦ rfl) (by intros; exact Subsingleton.elim _ _))
  have hL : IsKappaFiltered (L.obj (nerve I)) κ :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff (nerve I) κ).2
        ((isKappaFiltered_iff_shared _ _).1 hI))
  exact (isKappaFiltered_iff_shared _ _).2
    ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e κ).1
      ((isKappaFiltered_iff_shared _ _).1 hL))

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Example 5.4.2.7 / Proposition 5.3.5.12** (compact-generation form):
for every small simplicial set `S : SSet.{u}` and every `u`-small regular cardinal `κ`,
the presheaf ∞-category `printedPresheaves S` is `κ`-accessible. -/
theorem isKappaAccessibleQuasicategory_printedPresheaves (S : SSet.{u})
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} (printedPresheaves S) κ := by
  let X := printedPresheaves S
  let L := SSet.uliftFunctor.{u + 1, u}
  let hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} X κ :=
    hasSmallKappaFilteredColimits_printedPresheaves S hκ
  -- Step 1: Index all `κ`-small diagrams `M ⟶ S` in `Type u`, and choose a colimit vertex
  -- in `printedPresheaves S` for each.
  let Idx : Type u := { p : Σ M : RawBoundedSSet κ, (M.toSSet ⟶ S) //
    HasCardinalLT p.1.toSSet.N κ }
  let chooseCone (t : Idx) :
      { c : simplicialRightCone (L.obj t.1.1.toSSet) ⟶ X //
        simplicialRightConeDiagram.app _ ≫ c = L.map t.1.2 ≫ printedYonedaEmbedding S ∧
        IsColimitDiagram c } := by
    let : FunctorToTypes.Small.{u} (L.obj t.1.1.toSSet) := fun _ ↦ Small.mk' Equiv.ulift
    have hEx := admitsSmallColimits_printedPresheaves S (L.map t.1.2 ≫ printedYonedaEmbedding S)
    exact ⟨hEx.choose, hEx.choose_spec⟩
  let rep (t : Idx) : X _⦋0⦌ := colimitConeApex (chooseCone t).1
  have hRepComp (t : Idx) : IsKappaCompactObject.{u + 1, u, u} κ (rep t) := by
    have hN : HasCardinalLT (L.obj t.1.1.toSSet).N κ :=
      hasCardinalLT_ulift_nonDegenerate t.2
    refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hCol hN
      (chooseCone t).1 (chooseCone t).2.2 fun l ↦ ?_
    rw [(chooseCone t).2.1]
    exact isKappaCompactObject_printedYonedaVertex S hκ (t.1.2.app (op ⦋0⦌) l.down)
  -- Step 2: Form the small full subcategory `F_small` on `Set.range rep`, its replete closure
  -- `F_rep`, and an essentially small model `B ⟶ F_rep ⟶ X`.
  let R : Set (X _⦋0⦌) := Set.range rep
  let : Small.{u} R := small_range rep
  let P_small : ObjectProperty X.HomotopyCategory := fun v ↦ SSet.HomotopyCategory.objEquiv v ∈ R
  let P_rep : ObjectProperty X.HomotopyCategory :=
    fun v ↦ ∃ t : Idx, Nonempty (v ≅ SSet.HomotopyCategory.mk (rep t))
  let F_small := fullSubcategory X P_small
  let F_rep := fullSubcategory X P_rep
  have hSmallF : IsEssentiallySmallQuasicategory.{u} F_small.toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall X).1
      (locallySmall_printedPresheaves S) R inferInstance
  obtain ⟨B, hSmallB, hBq, eSmall, heSmall⟩ := hSmallF
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  let : InnerFibration F_small.ι := innerFibration_fullSubcategory_ι P_small
  let : InnerFibration F_rep.ι := innerFibration_fullSubcategory_ι P_rep
  let : F_small.toSSet.Quasicategory := quasicategory_of_innerFibration F_small.ι
  let : F_rep.toSSet.Quasicategory := quasicategory_of_innerFibration F_rep.ι
  have hLe : F_small ≤ F_rep := by
    intro d x hx
    rw [mem_fullSubcategory_obj] at hx ⊢
    intro v
    rcases hx v with ⟨t, ht⟩
    exact ⟨t, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk ht.symm)⟩⟩
  let j : F_small.toSSet ⟶ F_rep.toSSet := Subcomplex.homOfLE hLe
  have hj_cat : categoricalEquivalences j := by
    rw [LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
    refine ⟨⟨fun v ↦ ?_⟩, fun x y ↦ ?_⟩
    · let vX := SSet.HomotopyCategory.objEquiv v
      have hvProp : P_rep (SSet.HomotopyCategory.mk vX.val) :=
        (mem_fullSubcategory_obj_zero P_rep vX.val).1 vX.property
      obtain ⟨t, ⟨eV⟩⟩ := hvProp
      obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P_rep).ordinary
      let w : F_small.toSSet _⦋0⦌ :=
        ⟨rep t, (mem_fullSubcategory_obj_zero P_small (rep t)).2 ⟨t, rfl⟩⟩
      refine ⟨SSet.HomotopyCategory.mk w, ⟨?_⟩⟩
      have hEq1 : (SSet.mapHomotopyCategory F_rep.ι).obj
          ((SSet.mapHomotopyCategory j).obj (SSet.HomotopyCategory.mk w)) =
          SSet.HomotopyCategory.mk (rep t) := rfl
      have hEq2 : (SSet.mapHomotopyCategory F_rep.ι).obj v =
          SSet.HomotopyCategory.mk vX.val := by
        have hv' : v = SSet.HomotopyCategory.mk vX :=
          (SSet.HomotopyCategory.objEquiv.symm_apply_apply v).symm
        rw [hv']; rfl
      exact ff.preimageIso (eqToIso hEq1 ≪≫ eV.symm ≪≫ eqToIso hEq2.symm)
    · let mJ := LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y
      let mR := LeanFormalizations.Quasicategories.rightMappingSpaceMap F_rep.ι
        (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
      let mS := LeanFormalizations.Quasicategories.rightMappingSpaceMap F_small.ι x y
      have h1 : IsIso mS := isIso_rightMappingSpaceMap_fullSubcategory_ι P_small x y
      have h2 : IsIso mR := isIso_rightMappingSpaceMap_fullSubcategory_ι P_rep
        (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
      have hCompMap : mJ ≫ mR = mS :=
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp j F_rep.ι x y).symm
      have hJiso : IsIso mJ := by
        refine ⟨⟨mR ≫ inv mS, ?_, ?_⟩⟩
        · rw [← Category.assoc, hCompMap, IsIso.hom_inv_id]
        · apply (cancel_mono mR).1
          rw [Category.assoc, Category.assoc, hCompMap, IsIso.inv_hom_id, Category.comp_id,
            Category.id_comp]
      exact hasSimplicialHomotopyInverse_of_isIso mJ
  let eRep : B ⟶ F_rep.toSSet := eSmall ≫ j
  have heRep : categoricalEquivalences eRep :=
    categoricalEquivalences.comp_mem _ _ heSmall hj_cat
  let fB : B ⟶ X := eRep ≫ F_rep.ι
  have hfB : SimplicialMap.IsFullyFaithful fB := by
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    intro x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (eRep.app (op ⦋0⦌) x) (eRep.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (fB.app (op ⦋0⦌) x) (fB.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have h1 := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      eRep).1 heRep).2 x y
    have h2 : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap F_rep.ι
        (eRep.app (op ⦋0⦌) x) (eRep.app (op ⦋0⦌) y)) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι P_rep _ _
    have h1Iso : IsIso (toKanHomotopyCategory.{u + 1}.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap eRep x y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Functor.map_comp]
    infer_instance
  have hCompB (b : B _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} κ (fB.app (op ⦋0⦌) b) := by
    have hb : P_rep (SSet.HomotopyCategory.mk (fB.app (op ⦋0⦌) b)) :=
      (mem_fullSubcategory_obj_zero P_rep _).1 (eRep.app (op ⦋0⦌) b).property
    obtain ⟨t, ⟨et⟩⟩ := hb
    exact (hRepComp t).of_iso et.symm
  obtain ⟨gRep, _, hgRep_eRep⟩ := (categoricalEquivalences_iff_exists_inverse eRep).1 heRep
  have hgRep_hom : AreHomotopic (gRep ≫ eRep) (𝟙 F_rep.toSSet) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgRep_eRep
  -- Step 3: Express every presheaf `x : X _⦋0⦌` as a `u`-small `κ`-filtered colimit of
  -- `κ`-small colimits of representables via HTT Lemma 5.1.5.3 + Corollary 4.2.3.10/11.
  refine ⟨hCol, B, inferInstance, inferInstance, fB, hfB, hCompB, fun x ↦ ?_⟩
  let K := printedYonedaDensityIndex S x
  let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall S x
  let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
  let eK : L.obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u, u + 1} K
  let ffL := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  let p₀ : K₀ ⟶ S :=
    ffL.preimage (eK.hom ≫ PointwiseKanExtension.linkProjection
      (printedYonedaEmbedding S) (SSet.const (X := (Δ[0] : SSet.{u + 1})) x))
  have hp₀ : L.map p₀ ≫ printedYonedaEmbedding S = eK.hom ≫ printedYonedaDensityDiagram S x := by
    change L.map (ffL.preimage _) ≫ printedYonedaEmbedding S = _
    rw [ffL.map_preimage, Category.assoc]
  let p : L.obj K₀ ⟶ X := L.map p₀ ≫ printedYonedaEmbedding S
  -- Build the `κ`-filtered poset of `κ`-small subcomplexes of `K₀`, lifted to `Type (u + 1)`.
  let I₀ : Type u := SmallSubcomplex K₀ κ
  let I : Type (u + 1) := ULift.{u + 1} I₀
  let φ : I →o (L.obj K₀).Subcomplex :=
    ⟨fun a ↦ uliftSubcomplex.{u, u + 1} a.down.val, fun _ _ h ↦ uliftSubcomplex_mono h⟩
  let F := DiagramDecomposition.subcomplexDiagram φ
  have hDirI₀ : IsDirectedOrder I₀ := ⟨fun a b ↦ by
    let s : Set I₀ := {a, b}
    let : Finite s := ((Set.finite_singleton b).insert a).to_subtype
    obtain ⟨c, hc⟩ := SmallSubcomplex.exists_upperBound hκ s
      (hasCardinalLT_of_finite _ _ hκ.aleph0_le)
    exact ⟨c, hc a (Set.mem_insert _ _), hc b (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩⟩
  let : IsDirectedOrder I := ⟨fun a b ↦ by
    obtain ⟨c, hac, hbc⟩ := hDirI₀.directed a.down b.down
    exact ⟨ULift.up c, hac, hbc⟩⟩
  have hTop : (⨆ a : I, φ a) = ⊤ :=
    uliftSubcomplex_iSup_eq_top (fun a : I₀ ↦ a.val) (SmallSubcomplex.iSup_eq_top K₀ hκ)
  have hLiftConds :=
    (DiagramDecomposition.simplexLiftConditions_subcomplexDiagram_iff φ).2
      (fun _ σ ↦ DiagramDecomposition.isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram
        φ hTop σ)
  have hRight : IsRightAnodyne (DiagramDecomposition.nerveInclusion F) :=
    DiagramDecomposition.isRightAnodyne_nerveInclusion F hLiftConds.1 hLiftConds.2
  have hStageEx (a : I) :
      ∃ q : simplicialRightCone (F.obj a).left ⟶ X,
        simplicialRightConeDiagram.app (F.obj a).left ≫ q = (F.obj a).hom ≫ p ∧
        IsColimitDiagram q := by
    let : FunctorToTypes.Small.{u} (F.obj a).left := fun _ ↦
      small_of_injective (ULift.down_injective.comp Subtype.val_injective)
    exact admitsSmallColimits_printedPresheaves S ((F.obj a).hom ≫ p)
  choose qStage hqStageBase hqStageCol using hStageEx
  obtain ⟨r, hrPrefix, hrCone⟩ :=
    DiagramDecomposition.exists_decomposition_extension F p qStage hqStageBase hqStageCol
  have hStageCol (a : I) : IsColimitDiagram (DiagramDecomposition.coneMap F a ≫ r) := by
    rw [hrCone a]
    exact hqStageCol a
  -- Transfer the density colimit at `x` from `p` to `dI := nerveInclusion F ≫ r`.
  let cP : simplicialRightCone (L.obj K₀) ⟶ X :=
    simplicialRightConeFunctor.map eK.hom ≫ printedYonedaDensityCone S x
  have hcP_base : simplicialRightConeDiagram.app (L.obj K₀) ≫ cP = p := by
    dsimp only [cP, p]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eK.hom, Functor.id_map,
      Category.assoc, printedYonedaDensityCone_diagram, hp₀]
  have hcP_col : IsColimitDiagram cP := by
    let : IsIso eK.hom := Iso.isIso_hom eK
    exact ((isCofinal_of_isIso eK.hom).isColimitDiagram_reindex_iff _).2
      (isColimitDiagram_printedYonedaDensityCone S x)
  have hcP_apex : colimitConeApex cP = x := by
    have hpPt : simplicialRightConePoint.app (L.obj K₀) ≫
        simplicialRightConeFunctor.map eK.hom = simplicialRightConePoint.app K :=
      (simplicialJoinInr_naturality eK.hom (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
    have hEq : simplicialRightConePoint.app (L.obj K₀) ≫ cP =
        SSet.const (X := (Δ[0] : SSet.{u + 1})) x := by
      dsimp only [cP]
      rw [← Category.assoc, hpPt, printedYonedaDensityCone_apex]
    exact (congrArg SSet.yonedaEquiv hEq).trans (SSet.yonedaEquiv_const x)
  let cP_v : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨cP, hcP_base⟩
  have hcP_v_proj : (simplicialUndercategoryProjection p).app (op ⦋0⦌) cP_v = x := by
    have h1 : SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection p).app (op ⦋0⦌) cP_v) =
        simplicialRightConePoint.app (L.obj K₀) ≫ cP := by
      rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
        ← simplicialUndercategoryVertexEquiv_apply_val]
      dsimp only [cP_v]
      rw [Equiv.apply_symm_apply]
      rfl
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [Equiv.apply_symm_apply] at h2
    exact h2.trans hcP_apex
  have hcP_v_init : SimplicialMap.IsHInitial cP_v := by
    rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram]
    dsimp only [cP_v]
    rw [Equiv.apply_symm_apply]
    exact hcP_col
  let dI : nerve I ⟶ X := DiagramDecomposition.nerveInclusion F ≫ r
  obtain ⟨cI_v, hcI_proj, hcI_init⟩ :=
    (DiagramDecomposition.exists_colimit_at_iff F p r hrPrefix hStageCol hRight x).1
      ⟨cP_v, hcP_v_proj, hcP_v_init⟩
  let cI : simplicialRightCone (nerve I) ⟶ X := (simplicialUndercategoryVertexEquiv dI cI_v).val
  have hcI_base : simplicialRightConeDiagram.app (nerve I) ≫ cI = dI :=
    (simplicialUndercategoryVertexEquiv dI cI_v).property
  have hcI_col : IsColimitDiagram cI :=
    (isInfinityColimit_iff_isColimitDiagram dI cI_v).1
      ((isInfinityColimit_iff_isHInitial dI cI_v).2 hcI_init)
  have hcI_apex : colimitConeApex cI = x := by
    have h1 : SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection dI).app (op ⦋0⦌) cI_v) =
        simplicialRightConePoint.app (nerve I) ≫ cI := by
      rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
        ← simplicialUndercategoryVertexEquiv_apply_val]
      rfl
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [Equiv.apply_symm_apply] at h2
    exact h2.symm.trans hcI_proj
  -- Every vertex of `dI` is the apex of a `κ`-small colimit of representables, hence in `F_rep`.
  have hdI_mem (k : (nerve I) _⦋0⦌) :
      P_rep (SSet.HomotopyCategory.mk (dI.app (op ⦋0⦌) k)) := by
    let a : I := nerveEquiv k
    have hk : nerveEquiv.symm a = k := Equiv.symm_apply_apply nerveEquiv k
    obtain ⟨M, ⟨eM⟩⟩ := exists_iso_rawBoundedSSet hκ a.down.property
    have hMN : HasCardinalLT M.toSSet.N κ :=
      a.down.property.of_injective
        (fun s ↦ SSet.N.mk (eM.inv.app (op ⦋s.dim⦌) s.simplex)
          ((SSet.nonDegenerate_iff_of_mono eM.inv s.simplex).2 s.nonDegenerate))
        (fun s t h ↦ by
          have hS : SSet.S.map eM.inv s.toS = SSet.S.map eM.inv t.toS :=
            (SSet.N.ext_iff _ _).1 h
          have hId (z : M.toSSet.S) : SSet.S.map eM.hom (SSet.S.map eM.inv z) = z := by
            obtain ⟨n, x, rfl⟩ := z.mk_surjective
            change SSet.S.mk (eM.hom.app (op ⦋n⦌) (eM.inv.app (op ⦋n⦌) x)) = SSet.S.mk x
            have hx : eM.hom.app (op ⦋n⦌) (eM.inv.app (op ⦋n⦌) x) = x := by
              have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app eM.inv_hom_id (op ⦋n⦌)) x
              simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
                ConcreteCategory.id_apply] using hcomp
            rw [hx]
          exact (SSet.N.ext_iff s t).2 (by
            rw [← hId s.toS, ← hId t.toS, hS]))
    let t : Idx := ⟨⟨M, eM.inv ≫ a.down.val.ι ≫ p₀⟩, hMN⟩
    let eStage : L.obj M.toSSet ≅ (F.obj a).left :=
      L.mapIso eM.symm ≪≫ uliftSubcomplexIso.{u, u + 1} a.down.val
    let cA : simplicialRightCone (L.obj M.toSSet) ⟶ X :=
      simplicialRightConeFunctor.map eStage.hom ≫ qStage a
    have hcA_col : IsColimitDiagram cA := by
      let : IsIso eStage.hom := Iso.isIso_hom eStage
      exact ((isCofinal_of_isIso eStage.hom).isColimitDiagram_reindex_iff _).2 (hqStageCol a)
    have hcA_base : simplicialRightConeDiagram.app (L.obj M.toSSet) ≫ cA =
        L.map t.1.2 ≫ printedYonedaEmbedding S := by
      dsimp only [cA, t]
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eStage.hom, Functor.id_map,
        Category.assoc, hqStageBase a]
      change (L.map eM.inv ≫ (uliftSubcomplexIso.{u, u + 1} a.down.val).hom) ≫
        (uliftSubcomplex.{u, u + 1} a.down.val).ι ≫ L.map p₀ ≫ printedYonedaEmbedding S = _
      rw [Category.assoc, ← Category.assoc (uliftSubcomplexIso.{u, u + 1} a.down.val).hom,
        uliftSubcomplexIso_ι, ← Category.assoc, ← Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, Category.assoc]
    have hSameBase : AreHomotopic (simplicialRightConeDiagram.app _ ≫ cA)
        (simplicialRightConeDiagram.app _ ≫ (chooseCone t).1) := by
      rw [hcA_base, (chooseCone t).2.1]
      exact AreHomotopic.refl _
    obtain ⟨eApex⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hcA_col (chooseCone t).2.2 hSameBase
    have hApex1 : colimitConeApex cA = colimitConeApex (qStage a) := by
      have hpPt : simplicialRightConePoint.app (L.obj M.toSSet) ≫
          simplicialRightConeFunctor.map eStage.hom =
          simplicialRightConePoint.app (F.obj a).left :=
        (simplicialJoinInr_naturality eStage.hom (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
      exact congrArg SSet.yonedaEquiv (by
        change simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map eStage.hom ≫ qStage a = _
        rw [← Category.assoc, hpPt]; rfl)
    have hApex2 : colimitConeApex (qStage a) = dI.app (op ⦋0⦌) k := by
      have hPt := DiagramDecomposition.coneMap_vertex F a
      calc colimitConeApex (qStage a)
          = (qStage a).app (op ⦋0⦌) (simplicialRightConeVertex (F.obj a).left) := rfl
        _ = (DiagramDecomposition.coneMap F a ≫ r).app (op ⦋0⦌)
              (simplicialRightConeVertex (F.obj a).left) := by rw [hrCone a]
        _ = r.app (op ⦋0⦌) ((DiagramDecomposition.coneMap F a).app (op ⦋0⦌)
              (simplicialRightConeVertex (F.obj a).left)) := rfl
        _ = r.app (op ⦋0⦌) (DiagramDecomposition.vertex F a) := by rw [hPt]
        _ = dI.app (op ⦋0⦌) k := by rw [← hk]; rfl
    exact ⟨t, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk (hApex2.symm.trans hApex1.symm)) ≪≫ eApex⟩⟩
  -- Factor `dI` through `F_rep` and then `B` via `gRep`.
  let dI_F : nerve I ⟶ F_rep.toSSet :=
    Subcomplex.lift dI (by
      rintro d s ⟨y, rfl⟩
      rw [mem_fullSubcategory_obj]
      intro v
      have hNat := ConcreteCategory.congr_hom (dI.naturality v.op) y
      change P_rep (SSet.HomotopyCategory.mk ((dI.app d ≫ X.map v.op) y))
      rw [← hNat]
      exact hdI_mem _)
  have hdI_F_ι : dI_F ≫ F_rep.ι = dI := Subcomplex.lift_ι dI _
  let dI_B : nerve I ⟶ B := dI_F ≫ gRep
  let : FunctorToTypes.Small.{u} (nerve I) := small_nerve_liftedPoset I₀
  have hIfilt : IsKappaFiltered (nerve I) κ :=
    isKappaFiltered_nerve_ulift (SmallSubcomplex.isKappaFiltered_nerve hκ)
  obtain ⟨cI', hcI'_base, hcI'_col⟩ := hCol.exists_colimit hIfilt (dI_B ≫ fB)
  have hBaseHom : AreHomotopic (simplicialRightConeDiagram.app _ ≫ cI')
      (simplicialRightConeDiagram.app _ ≫ cI) := by
    rw [hcI'_base, hcI_base]
    change AreHomotopic (dI_F ≫ (gRep ≫ eRep) ≫ F_rep.ι) dI
    rw [← hdI_F_ι]
    have h1 := (hgRep_hom.comp_right F_rep.ι).comp_left dI_F
    simpa only [Category.id_comp, Category.assoc] using h1
  obtain ⟨eI'⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hcI'_col hcI_col hBaseHom
  exact ⟨nerve I, inferInstance, hIfilt, dI_B, cI', hcI'_base, hcI'_col,
    ⟨eI' ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk hcI_apex)⟩⟩

/-- Every presheaf ∞-category `printedPresheaves S` is `ω`-accessible (compactly generated). -/
theorem isCompactlyGenerated_printedPresheaves (S : SSet.{u}) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} (printedPresheaves S) Cardinal.aleph0.{u} :=
  isKappaAccessibleQuasicategory_printedPresheaves S Cardinal.isRegular_aleph0

/-- **HTT Example 5.4.2.7** (compact-generation accessibility): for every small simplicial
set `S : SSet.{u}`, `printedPresheaves S` is accessible. -/
theorem isAccessibleQuasicategory_printedPresheaves (S : SSet.{u}) :
    IsAccessibleQuasicategory.{u, u + 1} (printedPresheaves S) :=
  ⟨isLocallySmallQuasicategory_printedPresheaves S,
    Cardinal.aleph0.{u}, isCompactlyGenerated_printedPresheaves S⟩

/-- **HTT Remark 5.5.3.7** (first part): for every small simplicial set `S : SSet.{u}`,
the presheaf ∞-category `printedPresheaves S` is presentable. -/
theorem isPresentableQuasicategory_printedPresheaves (S : SSet.{u}) :
    IsPresentableQuasicategory.{u, u + 1} (printedPresheaves S) :=
  ⟨isAccessibleQuasicategory_printedPresheaves S, admitsSmallColimits_printedPresheaves S⟩

/-- **HTT Example 5.4.2.7 / Remark 5.5.3.7** for `S = Δ[0]`: the ∞-category `spaces.{u}` of
small spaces is presentable (and `κ`-accessible for every small regular cardinal `κ`). -/
theorem isKappaAccessibleQuasicategory_spaces {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} spaces.{u} κ :=
  isKappaAccessibleQuasicategory_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso presheaves.pointIso.{u}.hom)
    (isKappaAccessibleQuasicategory_printedPresheaves (Δ[0] : SSet.{u}) hκ)

/-- **HTT Example 5.5.1.8 / Remark 5.5.3.7** for `S = Δ[0]`: `spaces.{u}` is presentable. -/
theorem isPresentableQuasicategory_spaces :
    IsPresentableQuasicategory.{u, u + 1} spaces.{u} :=
  IsPresentableQuasicategory.of_categoricalEquivalences
    (categoricalEquivalences.of_isIso presheaves.pointIso.{u}.hom)
    (isPresentableQuasicategory_printedPresheaves (Δ[0] : SSet.{u}))

/-! ### Section 3: Presentability in an arbitrary ambient universe `max (u + 1) w` -/

private def shrinkFromAmbientIso (K : SSet.{max (u + 1) w}) [FunctorToTypes.Small.{u} K] :
    (SSet.uliftFunctor.{w, u + 1}).obj
      ((SSet.uliftFunctor.{u + 1, u}).obj (FunctorToTypes.shrink.{u} K)) ≅ K := by
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ (equivShrink.{u} (K.obj d)).symm x.down.down
      invFun := fun x ↦ ULift.up (ULift.up (equivShrink.{u} (K.obj d) x))
      left_inv := fun ⟨⟨x⟩⟩ ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply]
      right_inv := fun x ↦ Equiv.symm_apply_apply _ _ }) ?_
  intro d₁ d₂ f
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x⟩⟩
  change (equivShrink.{u} (K.obj d₂)).symm
      (equivShrink.{u} (K.obj d₂) (K.map f ((equivShrink.{u} (K.obj d₁)).symm x))) =
    K.map f ((equivShrink.{u} (K.obj d₁)).symm x)
  exact Equiv.symm_apply_apply _ _

private theorem small_shrinkFromAmbient (K : SSet.{max (u + 1) w}) [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj (FunctorToTypes.shrink.{u} K)) :=
  fun _ ↦ Small.mk' Equiv.ulift

private theorem isLocallySmallQuasicategory_ambientLift (C : SSet.{u + 1}) [C.Quasicategory]
    (hC : IsLocallySmallQuasicategory.{u, u + 1} C) :
    IsLocallySmallQuasicategory.{u, max (u + 1) w}
      ((SSet.uliftFunctor.{w, u + 1}).obj C) := by
  let L := SSet.uliftFunctor.{w, u + 1}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  intro x y
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  obtain ⟨K, hKs, hKk, f, hf⟩ := hC x y
  let : FunctorToTypes.Small.{u} K := hKs
  let : K.KanComplex := hKk
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  refine ⟨L.obj K, IndAmbient.small_lift.{u + 1, w, u} K, (kanComplex_ulift_iff K).2 hKk,
    L.map f ≫ (liftRightMappingIso.{u + 1, w} x y).hom, ?_⟩
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u + 1, w} f).2 hf)
    (simplicialGeometricWeakEquivalences.of_isIso _)

private theorem hasSmallKappaFilteredColimits_ambientLift (C : SSet.{u + 1}) [C.Quasicategory]
    {κ : Cardinal.{u}} (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) :
    HasSmallKappaFilteredColimits.{max (u + 1) w, u, u}
      ((SSet.uliftFunctor.{w, u + 1}).obj C) κ := by
  let L := SSet.uliftFunctor.{w, u + 1}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u + 1, w}
  refine ⟨inferInstance, hC.isRegular, fun {K} hKs hK d ↦ ?_⟩
  let : FunctorToTypes.Small.{u} K := hKs
  let K₀ := (SSet.uliftFunctor.{u + 1, u}).obj (FunctorToTypes.shrink.{u} K)
  let : FunctorToTypes.Small.{u} K₀ := small_shrinkFromAmbient.{u, w} K
  let e : L.obj K₀ ≅ K := shrinkFromAmbientIso.{u, w} K
  have hK₀ : IsKappaFiltered K₀ κ :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K₀ κ).1
        ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e κ).2
          ((isKappaFiltered_iff_shared _ _).1 hK)))
  obtain ⟨c₀, hc₀Base, hc₀Col⟩ := hC.exists_colimit hK₀ (ff.preimage (e.hom ≫ d))
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u + 1, w} c₀, ?_, ?_⟩
  · rw [← Category.assoc, ← simplicialRightConeDiagram.naturality e.inv, Functor.id_map,
      Category.assoc, IndAmbient.liftCone_diagram, hc₀Base, ff.map_preimage, e.inv_hom_id_assoc]
  · let : IsIso e.inv := Iso.isIso_inv e
    exact ((isCofinal_of_isIso e.inv).isColimitDiagram_reindex_iff _).2
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, w} c₀).2 hc₀Col)

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaCompactObject_ambientLift (C : SSet.{u + 1}) [C.Quasicategory]
    {κ : Cardinal.{u}} {x : C _⦋0⦌}
    (hx : IsKappaCompactObject.{u + 1, u, u} κ x) :
    IsKappaCompactObject.{max (u + 1) w, u, u} κ
      (C := (SSet.uliftFunctor.{w, u + 1}).obj C) (ULift.up x) := by
  let L := SSet.uliftFunctor.{w, u + 1}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  refine ⟨hasSmallKappaFilteredColimits_ambientLift.{u, w} C hx.1, fun {K} hKs hK c hc ↦ ?_⟩
  let : FunctorToTypes.Small.{u} K := hKs
  let K₀ := (SSet.uliftFunctor.{u + 1, u}).obj (FunctorToTypes.shrink.{u} K)
  let : FunctorToTypes.Small.{u} K₀ := small_shrinkFromAmbient.{u, w} K
  let e : L.obj K₀ ≅ K := shrinkFromAmbientIso.{u, w} K
  have hK₀ : IsKappaFiltered K₀ κ :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K₀ κ).1
        ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e κ).2
          ((isKappaFiltered_iff_shared _ _).1 hK)))
  let c' : simplicialRightCone (L.obj K₀) ⟶ L.obj C :=
    simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ c
  let c₀ : simplicialRightCone K₀ ⟶ C := IndAmbient.descendCone.{u + 1, w} c'
  have hc₀ : IsColimitDiagram c₀ := by
    rw [← IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, w}, IndAmbient.liftCone_descendCone]
    exact (isColimitDiagram_precomp_iso_iff e c).2 hc
  have hG₀ : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (fixedSourceArrowsTarget x) c₀)
        (simplicialRightConeDiagram.app K₀)) :=
    ((compactPullbackZigzag (fixedSource_zigzag_pointUnder_local x) c₀).geometric_restriction_iff
      (simplicialRightConeDiagram.app K₀)).2
      ((isColimitDiagram_compactTestCone_iff x c₀).1 (hx.2 hK₀ c₀ hc₀))
  have hG' := (geometric_pullback_liftCone_iff
    (fixedSourceArrowsTarget x) c₀
    (fixedSourceArrowsTarget (X := L.obj C) (ULift.up x))
    (IndAmbient.liftFixedSourceIso.{u + 1, w} x)
    (IndAmbient.liftFixedSourceIso_target.{u + 1, w} x)).2 hG₀
  rw [IndAmbient.liftCone_descendCone] at hG'
  have hG : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (fixedSourceArrowsTarget (X := L.obj C) (ULift.up x)) c)
        (simplicialRightConeDiagram.app K)) :=
    (geometric_pullback_precomp_iso_iff _ e c).1 hG'
  rw [isColimitDiagram_compactTestCone_iff]
  exact ((compactPullbackZigzag (fixedSource_zigzag_pointUnder_local (C := L.obj C) (ULift.up x)) c).geometric_restriction_iff
    (simplicialRightConeDiagram.app K)).1 hG

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaAccessibleQuasicategory_ambientLift (C : SSet.{u + 1}) [C.Quasicategory]
    {κ : Cardinal.{u}} (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ) :
    IsKappaAccessibleQuasicategory.{max (u + 1) w, u, u}
      ((SSet.uliftFunctor.{w, u + 1}).obj C) κ := by
  let L := SSet.uliftFunctor.{w, u + 1}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨hFilt, B, hBq, hBsmall, f, hfFF, hfComp, hGen⟩ := hC
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hBsmall
  refine ⟨hasSmallKappaFilteredColimits_ambientLift.{u, w} C hFilt,
    L.obj B, (quasicategory_ulift_iff B).2 hBq, IndAmbient.small_lift.{u + 1, w, u} B,
    L.map f, (isFullyFaithful_ulift_iff.{u + 1, w} f).2 hfFF, ?_, ?_⟩
  · rintro ⟨b⟩
    exact isKappaCompactObject_ambientLift.{u, w} C (hfComp b)
  · rintro ⟨x⟩
    obtain ⟨K, hKs, hK, d, c, hcd, hcol, hIso⟩ := hGen x
    let : FunctorToTypes.Small.{u} K := hKs
    have hKL : IsKappaFiltered (L.obj K) κ :=
      (isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K κ).2
          ((isKappaFiltered_iff_shared _ _).1 hK))
    refine ⟨L.obj K, IndAmbient.small_lift.{u + 1, w, u} K, hKL,
      L.map d, IndAmbient.liftCone.{u + 1, w} c, ?_,
      (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, w} c).2 hcol, ?_⟩
    · rw [IndAmbient.liftCone_diagram, hcd, Functor.map_comp]
    · have hApex : (IndAmbient.liftCone.{u + 1, w} c).app (op ⦋0⦌)
          (simplicialRightConeVertex (L.obj K)) =
          ULift.up (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
        have hPt := IndAmbient.liftCone_point.{u + 1, w} c
        exact congrArg (fun m : (Δ[0] : SSet.{max (u + 1) w}) ⟶ L.obj C ↦ SSet.yonedaEquiv m) hPt
      rw [hApex]
      exact (homotopyCategory_ulift_iso_iff.{u + 1, w} _ _).2 hIso

/-- The ambient presheaf quasicategory `PresheafAmbient.presheaves.{u, w} S` admits all
`u`-small colimits. -/
theorem admitsSmallColimits_ambientPresheaves (S : SSet.{u}) :
    PresheafAmbient.AdmitsSmallColimits.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} S) :=
  fun {_} hK d ↦ admitsColimitsIndexedBy_presheaves.{u, w} S hK d

/-- The ambient presheaf quasicategory `PresheafAmbient.presheaves.{u, w} S` is locally
`u`-small. -/
theorem isLocallySmallQuasicategory_ambientPresheaves (S : SSet.{u}) :
    IsLocallySmallQuasicategory.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} S) :=
  isLocallySmallQuasicategory_ambientLift.{u, w} (printedPresheaves S)
    (isLocallySmallQuasicategory_printedPresheaves S)

/-- The ambient presheaf quasicategory `PresheafAmbient.presheaves.{u, w} S` is `κ`-accessible
for every `u`-small regular cardinal `κ`. -/
theorem isKappaAccessibleQuasicategory_ambientPresheaves (S : SSet.{u})
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{max (u + 1) w, u, u} (PresheafAmbient.presheaves.{u, w} S) κ :=
  isKappaAccessibleQuasicategory_ambientLift.{u, w} (printedPresheaves S)
    (isKappaAccessibleQuasicategory_printedPresheaves S hκ)

/-- The ambient presheaf quasicategory `PresheafAmbient.presheaves.{u, w} S` is accessible. -/
theorem isAccessibleQuasicategory_ambientPresheaves (S : SSet.{u}) :
    IsAccessibleQuasicategory.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} S) :=
  ⟨isLocallySmallQuasicategory_ambientPresheaves.{u, w} S,
    Cardinal.aleph0.{u},
    isKappaAccessibleQuasicategory_ambientPresheaves.{u, w} S Cardinal.isRegular_aleph0⟩

/-- **HTT Remark 5.5.3.7** (first part, arbitrary ambient universe): for every small simplicial
set `S : SSet.{u}`, `PresheafAmbient.presheaves.{u, w} S` is a presentable ∞-category. -/
theorem isPresentableQuasicategory_ambientPresheaves (S : SSet.{u}) :
    IsPresentableQuasicategory.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} S) :=
  ⟨isAccessibleQuasicategory_ambientPresheaves.{u, w} S,
    admitsSmallColimits_ambientPresheaves.{u, w} S⟩

/-! ### Section 4: Universal property for presentable targets (HTT Theorem 5.1.5.6) -/

/-- **HTT Remark 5.5.3.7 / Theorem 5.1.5.6** (ambient universe `max (u + 1) w`):
for every small simplicial set `S` and every presentable target ∞-category `D`, precomposition
with the Yoneda embedding induces a categorical equivalence `Fun^L(𝒫(S), D) ⟶ Fun(S, D)`. -/
theorem categoricalEquivalences_yonedaRestriction_of_isPresentable (S : SSet.{u})
    {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D) :
    categoricalEquivalences (PresheafAmbient.yonedaRestriction.{u, w} S D) :=
  PresheafAmbient.categoricalEquivalences_yonedaRestriction.{u, w} S hD.2

/-- **HTT Remark 5.5.3.7 / Theorem 5.1.5.6** (native presheaf universe `u + 1`):
for every small simplicial set `S` and every presentable target ∞-category `D : SSet.{u + 1}`,
precomposition with `printedYonedaEmbedding S` induces a categorical equivalence
`Fun^L(𝒫(S), D) ⟶ Fun(S, D)`. -/
theorem categoricalEquivalences_printedYonedaRestriction_of_isPresentable (S : SSet.{u})
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    categoricalEquivalences (PresheafUniversalProperty.yonedaRestriction S D) :=
  PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction S hD.2

/-- For every presentable target `D` and every map `g : L(S) ⟶ D`, the space of small-colimit-
preserving extensions `𝒫(S) ⟶ D` along the Yoneda embedding is a contractible Kan complex. -/
theorem extensionSpace_contractibleKan_of_isPresentable (S : SSet.{u})
    {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D)
    (g : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj S) ⟶ D) :
    (extensionSpace smallShapes.{u, max (u + 1) w} (PresheafAmbient.yoneda.{u, w} S) g).KanComplex ∧
      trivialKanFibrations
        (terminal.from
          (extensionSpace smallShapes.{u, max (u + 1) w} (PresheafAmbient.yoneda.{u, w} S) g)) :=
  (isFreeCocompletion_yoneda.{u, w} S).extensionSpace_contractibleKan
    (fun {_} hK d ↦ @hD.2 _ hK d) (fun _ _ h ↦ (Set.notMem_empty _ h).elim)

/-- Every map `g : L(S) ⟶ D` into a presentable ∞-category `D` extends along the Yoneda
embedding, up to homotopy, to a small-colimit-preserving functor `F : 𝒫(S) ⟶ D`. -/
theorem exists_colimitPreserving_extension_of_isPresentable (S : SSet.{u})
    {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D)
    (g : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj S) ⟶ D) :
    ∃ F : PresheafAmbient.presheaves.{u, w} S ⟶ D,
      PresheafAmbient.PreservesSmallColimits.{u} F ∧
      AreHomotopic (PresheafAmbient.yoneda.{u, w} S ≫ F) g := by
  obtain ⟨F, hF, hFg⟩ := (isFreeCocompletion_yoneda.{u, w} S).exists_extension
    (D := D) (fun {_} hK d ↦ @hD.2 _ hK d) (g := g) (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
  exact ⟨F, fun {_} hK ↦ hF hK, hFg⟩

/-- Two small-colimit-preserving functors `F, F' : 𝒫(S) ⟶ D` into a presentable ∞-category
are homotopic if their restrictions along the Yoneda embedding are homotopic. -/
theorem areHomotopic_of_yoneda_comp_of_isPresentable (S : SSet.{u})
    {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D)
    {F F' : PresheafAmbient.presheaves.{u, w} S ⟶ D}
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F)
    (hF' : PresheafAmbient.PreservesSmallColimits.{u} F')
    (h : AreHomotopic (PresheafAmbient.yoneda.{u, w} S ≫ F)
      (PresheafAmbient.yoneda.{u, w} S ≫ F')) :
    AreHomotopic F F' :=
  (isFreeCocompletion_yoneda.{u, w} S).areHomotopic_of_comp
    (D := D) (fun {_} hK d ↦ @hD.2 _ hK d) (fun {_} hK ↦ @hF _ hK) (fun {_} hK ↦ @hF' _ hK) h

/-- Native-universe (`u + 1`) existence of small-colimit-preserving extensions into a
presentable target `D : SSet.{u + 1}`. -/
theorem exists_printed_colimitPreserving_extension_of_isPresentable (S : SSet.{u})
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (g : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ D) :
    ∃ F : printedPresheaves S ⟶ D,
      PresheafUniversalProperty.PreservesSmallColimits F ∧
      AreHomotopic (printedYonedaEmbedding S ≫ F) g := by
  obtain ⟨F, hF, hFg⟩ := (isFreeCocompletion_printedYonedaEmbedding S).exists_extension
    (D := D) (fun {_} hK d ↦ @hD.2 _ hK d) (g := g) (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
  exact ⟨F, fun {_} hK ↦ hF hK, hFg⟩

/-- Native-universe (`u + 1`) uniqueness up to homotopy of small-colimit-preserving extensions
into a presentable target `D : SSet.{u + 1}`. -/
theorem areHomotopic_of_printedYoneda_comp_of_isPresentable (S : SSet.{u})
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u + 1} D)
    {F F' : printedPresheaves S ⟶ D}
    (hF : PresheafUniversalProperty.PreservesSmallColimits F)
    (hF' : PresheafUniversalProperty.PreservesSmallColimits F')
    (h : AreHomotopic (printedYonedaEmbedding S ≫ F) (printedYonedaEmbedding S ≫ F')) :
    AreHomotopic F F' :=
  (isFreeCocompletion_printedYonedaEmbedding S).areHomotopic_of_comp
    (D := D) (fun {_} hK d ↦ @hD.2 _ hK d) (fun {_} hK ↦ @hF _ hK) (fun {_} hK ↦ @hF' _ hK) h

/-! ### Section 5: Functoriality `S ↦ 𝒫(S)` and homotopy-category left-adjoint interpretation -/

/-- The lifted source simplicial set of `PresheafAmbient.yoneda.{u, w} S`. -/
abbrev ambientSource (S : SSet.{u}) : SSet.{max (u + 1) w} :=
  PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj S)

/-- Action of `ambientSource` on morphisms of small simplicial sets. -/
abbrev ambientSourceMap {S T : SSet.{u}} (f : S ⟶ T) :
    ambientSource.{u, w} S ⟶ ambientSource.{u, w} T :=
  PresheafAmbient.ambientLift.{u, w}.map ((SSet.uliftFunctor.{u + 1, u}).map f)

/-- For any morphism `f : S ⟶ T` of small simplicial sets, the canonical small-colimit-preserving
pushforward `𝒫(f) : 𝒫(S) ⟶ 𝒫(T)` characterized up to homotopy by `j_S ≫ 𝒫(f) ≃ f ≫ j_T`. -/
@[expose] def presheafPushforward {S T : SSet.{u}} (f : S ⟶ T) :
    PresheafAmbient.presheaves.{u, w} S ⟶ PresheafAmbient.presheaves.{u, w} T :=
  (exists_colimitPreserving_extension_of_isPresentable.{u, w} S
    (isPresentableQuasicategory_ambientPresheaves.{u, w} T)
    (ambientSourceMap.{u, w} f ≫ PresheafAmbient.yoneda.{u, w} T)).choose

/-- `presheafPushforward f` preserves all `u`-small colimits. -/
theorem preservesSmallColimits_presheafPushforward {S T : SSet.{u}} (f : S ⟶ T) :
    PresheafAmbient.PreservesSmallColimits.{u} (presheafPushforward.{u, w} f) :=
  (exists_colimitPreserving_extension_of_isPresentable.{u, w} S
    (isPresentableQuasicategory_ambientPresheaves.{u, w} T)
    (ambientSourceMap.{u, w} f ≫ PresheafAmbient.yoneda.{u, w} T)).choose_spec.1

/-- The defining homotopy `j_S ≫ 𝒫(f) ≃ L(f) ≫ j_T` of `presheafPushforward f`. -/
theorem yoneda_comp_presheafPushforward_areHomotopic {S T : SSet.{u}} (f : S ⟶ T) :
    AreHomotopic (PresheafAmbient.yoneda.{u, w} S ≫ presheafPushforward.{u, w} f)
      (ambientSourceMap.{u, w} f ≫ PresheafAmbient.yoneda.{u, w} T) :=
  (exists_colimitPreserving_extension_of_isPresentable.{u, w} S
    (isPresentableQuasicategory_ambientPresheaves.{u, w} T)
    (ambientSourceMap.{u, w} f ≫ PresheafAmbient.yoneda.{u, w} T)).choose_spec.2

/-- Functoriality on identities: `𝒫(𝟙 S)` is homotopic to `𝟙 (𝒫(S))`. -/
theorem presheafPushforward_id_areHomotopic (S : SSet.{u}) :
    AreHomotopic (presheafPushforward.{u, w} (𝟙 S)) (𝟙 (PresheafAmbient.presheaves.{u, w} S)) := by
  refine areHomotopic_of_yoneda_comp_of_isPresentable.{u, w} S
    (isPresentableQuasicategory_ambientPresheaves.{u, w} S)
    (preservesSmallColimits_presheafPushforward.{u, w} (𝟙 S))
    (fun {K} _ q hq ↦ (congrArg (IsColimitDiagram (K := K)) (Category.comp_id q)).mpr hq) ?_
  have h1 := yoneda_comp_presheafPushforward_areHomotopic.{u, w} (𝟙 S)
  rw [ambientSourceMap, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp] at h1
  rwa [Category.comp_id]

/-- Functoriality on compositions: `𝒫(f ≫ g)` is homotopic to `𝒫(f) ≫ 𝒫(g)`. -/
theorem presheafPushforward_comp_areHomotopic {S T U : SSet.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    AreHomotopic (presheafPushforward.{u, w} (f ≫ g))
      (presheafPushforward.{u, w} f ≫ presheafPushforward.{u, w} g) := by
  refine areHomotopic_of_yoneda_comp_of_isPresentable.{u, w} S
    (isPresentableQuasicategory_ambientPresheaves.{u, w} U)
    (preservesSmallColimits_presheafPushforward.{u, w} (f ≫ g))
    (fun {K} _ q hq ↦
      (congrArg (IsColimitDiagram (K := K)) (Category.assoc q _ _)).mp
        (preservesSmallColimits_presheafPushforward.{u, w} g _
          (preservesSmallColimits_presheafPushforward.{u, w} f q hq))) ?_
  have hfg := yoneda_comp_presheafPushforward_areHomotopic.{u, w} (f ≫ g)
  have hf := (yoneda_comp_presheafPushforward_areHomotopic.{u, w} f).comp_right
    (presheafPushforward.{u, w} g)
  have hg := (yoneda_comp_presheafPushforward_areHomotopic.{u, w} g).comp_left
    (ambientSourceMap.{u, w} f)
  have hAssoc : AreHomotopic
      (PresheafAmbient.yoneda.{u, w} S ≫
        (presheafPushforward.{u, w} f ≫ presheafPushforward.{u, w} g))
      (ambientSourceMap.{u, w} (f ≫ g) ≫ PresheafAmbient.yoneda.{u, w} U) := by
    rw [← Category.assoc]
    refine hf.trans ?_
    rw [Category.assoc]
    refine hg.trans ?_
    dsimp only [ambientSourceMap]
    rw [Functor.map_comp, Functor.map_comp, Category.assoc]
    exact AreHomotopic.refl _
  exact hfg.trans hAssoc.symm

/-- Setoid of homotopy-equivalent simplicial maps `X ⟶ Y` (equivalence classes of objects of
`Fun(X, Y)`). -/
@[expose] def functorHomotopySetoid (X Y : SSet.{v}) [Y.Quasicategory] : Setoid (X ⟶ Y) where
  r := AreHomotopic
  iseqv := ⟨AreHomotopic.refl, AreHomotopic.symm, AreHomotopic.trans⟩

/-- Homotopy equivalence classes of functors `X ⟶ Y` (morphisms in the homotopy category of
∞-categories). -/
@[expose] def FunctorHomotopyClass (X Y : SSet.{v}) [Y.Quasicategory] : Type v :=
  Quotient (functorHomotopySetoid X Y)

/-- A small-colimit-preserving functor `C ⟶ D` between quasicategories. -/
abbrev ColimitPreservingFunctor (C D : SSet.{v}) :=
  { F : C ⟶ D // PresheafAmbient.PreservesSmallColimits.{u} F }

/-- Setoid of homotopy-equivalent small-colimit-preserving functors `C ⟶ D`. -/
@[expose] def colimitPreservingHomotopySetoid (C D : SSet.{v}) [D.Quasicategory] :
    Setoid (ColimitPreservingFunctor.{u, v} C D) where
  r F G := AreHomotopic F.1 G.1
  iseqv := ⟨fun F ↦ AreHomotopic.refl F.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Homotopy equivalence classes of small-colimit-preserving functors `C ⟶ D` (morphisms in
the homotopy category of presentable ∞-categories). -/
@[expose] def ColimitPreservingHomotopyClass (C D : SSet.{v}) [D.Quasicategory] : Type v :=
  Quotient (colimitPreservingHomotopySetoid.{u, v} C D)

/-- Constructor for `FunctorHomotopyClass`. -/
@[expose] def FunctorHomotopyClass.mk {X Y : SSet.{v}} [Y.Quasicategory] (f : X ⟶ Y) :
    FunctorHomotopyClass X Y :=
  Quotient.mk (functorHomotopySetoid X Y) f

/-- Constructor for `ColimitPreservingHomotopyClass`. -/
@[expose] def ColimitPreservingHomotopyClass.mk {C D : SSet.{v}} [D.Quasicategory]
    (F : C ⟶ D) (hF : PresheafAmbient.PreservesSmallColimits.{u} F) :
    ColimitPreservingHomotopyClass.{u, v} C D :=
  Quotient.mk (colimitPreservingHomotopySetoid.{u, v} C D) ⟨F, hF⟩

/-- Forgetful map from homotopy classes of colimit-preserving functors to homotopy classes of
all functors. -/
@[expose] def ColimitPreservingHomotopyClass.forget {C D : SSet.{v}} [D.Quasicategory] :
    ColimitPreservingHomotopyClass.{u, v} C D → FunctorHomotopyClass C D :=
  Quotient.lift (fun F ↦ FunctorHomotopyClass.mk F.1) (fun _ _ h ↦ Quotient.sound h)

/-- Precomposition of a homotopy class of functors `Y ⟶ Z` with an arbitrary simplicial map
`f : X ⟶ Y`. -/
@[expose] def FunctorHomotopyClass.precomp {X Y Z : SSet.{v}} [Z.Quasicategory] (f : X ⟶ Y) :
    FunctorHomotopyClass Y Z → FunctorHomotopyClass X Z :=
  Quotient.lift (fun g ↦ FunctorHomotopyClass.mk (f ≫ g))
    (fun _ _ hg ↦ Quotient.sound (hg.comp_left f))

/-- Composition of homotopy classes of functors. -/
@[expose] def FunctorHomotopyClass.comp {X Y Z : SSet.{v}} [Y.Quasicategory] [Z.Quasicategory] :
    FunctorHomotopyClass X Y → FunctorHomotopyClass Y Z → FunctorHomotopyClass X Z :=
  Quotient.lift₂ (fun f g ↦ FunctorHomotopyClass.mk (f ≫ g))
    (fun _ _ _ _ hf hg ↦ Quotient.sound ((hf.comp_right _).trans (hg.comp_left _)))

/-- Composition of homotopy classes of small-colimit-preserving functors. -/
@[expose] def ColimitPreservingHomotopyClass.comp {C D E : SSet.{v}} [D.Quasicategory]
    [E.Quasicategory] :
    ColimitPreservingHomotopyClass.{u, v} C D → ColimitPreservingHomotopyClass.{u, v} D E →
      ColimitPreservingHomotopyClass.{u, v} C E :=
  Quotient.lift₂
    (fun F G ↦ ColimitPreservingHomotopyClass.mk (F.1 ≫ G.1)
      (fun {K} _ q hq ↦
        (congrArg (IsColimitDiagram (K := K)) (Category.assoc q F.1 G.1)).mp (G.2 _ (F.2 q hq))))
    (fun _ _ _ _ hF hG ↦ Quotient.sound ((hF.comp_right _).trans (hG.comp_left _)))

/-- **HTT Remark 5.5.3.7** (homotopy-category adjunction bijection, arbitrary ambient universe):
for every small simplicial set `S : SSet.{u}` and every presentable ∞-category
`D : SSet.{max (u + 1) w}`, precomposition with the Yoneda embedding induces a canonical
bijection between homotopy classes of small-colimit-preserving functors `𝒫(S) ⟶ D` and
homotopy classes of functors `L(S) ⟶ D`. -/
@[expose] def yonedaHomotopyEquiv (S : SSet.{u}) (D : SSet.{max (u + 1) w}) [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D) :
    ColimitPreservingHomotopyClass.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} S) D ≃
      FunctorHomotopyClass (ambientSource.{u, w} S) D where
  toFun := Quotient.lift
    (fun F ↦ FunctorHomotopyClass.mk (PresheafAmbient.yoneda.{u, w} S ≫ F.1))
    (fun _ _ h ↦ Quotient.sound (h.comp_left _))
  invFun := Quotient.lift
    (fun g ↦
      let hEx := exists_colimitPreserving_extension_of_isPresentable.{u, w} S hD g
      ColimitPreservingHomotopyClass.mk hEx.choose hEx.choose_spec.1)
    (fun g₁ g₂ hg ↦ by
      apply Quotient.sound
      let h₁ := exists_colimitPreserving_extension_of_isPresentable.{u, w} S hD g₁
      let h₂ := exists_colimitPreserving_extension_of_isPresentable.{u, w} S hD g₂
      exact areHomotopic_of_yoneda_comp_of_isPresentable.{u, w} S hD
        h₁.choose_spec.1 h₂.choose_spec.1
        (h₁.choose_spec.2.trans (hg.trans h₂.choose_spec.2.symm)))
  left_inv := by
    intro F
    refine Quotient.inductionOn F fun ⟨F, hF⟩ ↦ ?_
    apply Quotient.sound
    let hEx := exists_colimitPreserving_extension_of_isPresentable.{u, w} S hD
      (PresheafAmbient.yoneda.{u, w} S ≫ F)
    exact areHomotopic_of_yoneda_comp_of_isPresentable.{u, w} S hD
      hEx.choose_spec.1 hF hEx.choose_spec.2
  right_inv := by
    intro g
    refine Quotient.inductionOn g fun g ↦ ?_
    apply Quotient.sound
    exact (exists_colimitPreserving_extension_of_isPresentable.{u, w} S hD g).choose_spec.2

@[simp]
theorem yonedaHomotopyEquiv_apply (S : SSet.{u}) {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D)
    (F : PresheafAmbient.presheaves.{u, w} S ⟶ D)
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F) :
    yonedaHomotopyEquiv.{u, w} S D hD (ColimitPreservingHomotopyClass.mk F hF) =
      FunctorHomotopyClass.mk (PresheafAmbient.yoneda.{u, w} S ≫ F) := rfl

/-- Naturality of `yonedaHomotopyEquiv` in the presentable target `D`: postcomposition with
any small-colimit-preserving functor `G : D ⟶ D'` commutes with the bijection. -/
theorem yonedaHomotopyEquiv_natural_right (S : SSet.{u})
    {D D' : SSet.{max (u + 1) w}} [D.Quasicategory] [D'.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D)
    (hD' : IsPresentableQuasicategory.{u, max (u + 1) w} D')
    (F : ColimitPreservingHomotopyClass.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} S) D)
    (G : ColimitPreservingHomotopyClass.{u, max (u + 1) w} D D') :
    yonedaHomotopyEquiv.{u, w} S D' hD' (ColimitPreservingHomotopyClass.comp F G) =
      FunctorHomotopyClass.comp (yonedaHomotopyEquiv.{u, w} S D hD F)
        (ColimitPreservingHomotopyClass.forget G) := by
  refine Quotient.inductionOn₂ F G fun ⟨F, hF⟩ ⟨G, hG⟩ ↦ ?_
  change FunctorHomotopyClass.mk (PresheafAmbient.yoneda.{u, w} S ≫ (F ≫ G)) =
    FunctorHomotopyClass.mk ((PresheafAmbient.yoneda.{u, w} S ≫ F) ≫ G)
  rw [Category.assoc]

/-- Naturality of `yonedaHomotopyEquiv` in the small simplicial set `S`: precomposition with
`𝒫(f) : 𝒫(S) ⟶ 𝒫(T)` corresponds to precomposition with `L(f) : L(S) ⟶ L(T)`. -/
theorem yonedaHomotopyEquiv_natural_left {S T : SSet.{u}} (f : S ⟶ T)
    {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D)
    (F : ColimitPreservingHomotopyClass.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} T) D) :
    yonedaHomotopyEquiv.{u, w} S D hD
        (ColimitPreservingHomotopyClass.comp
          (ColimitPreservingHomotopyClass.mk (presheafPushforward.{u, w} f)
            (preservesSmallColimits_presheafPushforward.{u, w} f)) F) =
      FunctorHomotopyClass.precomp (ambientSourceMap.{u, w} f)
        (yonedaHomotopyEquiv.{u, w} T D hD F) := by
  refine Quotient.inductionOn F fun ⟨F, hF⟩ ↦ ?_
  change Quotient.mk (functorHomotopySetoid _ _) _ = Quotient.mk (functorHomotopySetoid _ _) _
  apply Quotient.sound
  change AreHomotopic _ _
  have h := (yoneda_comp_presheafPushforward_areHomotopic.{u, w} f).comp_right F
  simpa only [Category.assoc] using h

/-- Universal-arrow formulation of the homotopy-category left-adjoint property: for every small
simplicial set `S`, presentable ∞-category `D`, and homotopy class `g : L(S) ⟶ D`, there is a
unique homotopy class `F : 𝒫(S) ⟶ D` of small-colimit-preserving functors factoring `g`
through the unit `j_S : L(S) ⟶ 𝒫(S)`. -/
theorem yonedaHomotopyEquiv_unit_universal (S : SSet.{u})
    {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D)
    (g : FunctorHomotopyClass (ambientSource.{u, w} S) D) :
    ∃! F : ColimitPreservingHomotopyClass.{u, max (u + 1) w}
        (PresheafAmbient.presheaves.{u, w} S) D,
      FunctorHomotopyClass.comp (FunctorHomotopyClass.mk (PresheafAmbient.yoneda.{u, w} S))
        (ColimitPreservingHomotopyClass.forget F) = g := by
  have hFactor (F : ColimitPreservingHomotopyClass.{u, max (u + 1) w}
      (PresheafAmbient.presheaves.{u, w} S) D) :
      FunctorHomotopyClass.comp (FunctorHomotopyClass.mk (PresheafAmbient.yoneda.{u, w} S))
        (ColimitPreservingHomotopyClass.forget F) =
        yonedaHomotopyEquiv.{u, w} S D hD F := by
    refine Quotient.inductionOn F fun ⟨F, hF⟩ ↦ rfl
  refine ⟨(yonedaHomotopyEquiv.{u, w} S D hD).symm g, ?_, ?_⟩
  · dsimp only
    rw [hFactor, Equiv.apply_symm_apply]
  · intro F hF
    rw [hFactor] at hF
    exact (yonedaHomotopyEquiv.{u, w} S D hD).injective (hF.trans (Equiv.apply_symm_apply _ g).symm)

/-- Native-universe (`u + 1`) canonical homotopy-class bijection for `printedPresheaves S`
and any presentable target `D : SSet.{u + 1}`. -/
@[expose] def printedYonedaHomotopyEquiv (S : SSet.{u}) (D : SSet.{u + 1}) [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    ColimitPreservingHomotopyClass.{u, u + 1} (printedPresheaves S) D ≃
      FunctorHomotopyClass ((SSet.uliftFunctor.{u + 1, u}).obj S) D where
  toFun := Quotient.lift
    (fun F ↦ FunctorHomotopyClass.mk (printedYonedaEmbedding S ≫ F.1))
    (fun _ _ h ↦ Quotient.sound (h.comp_left _))
  invFun := Quotient.lift
    (fun g ↦
      let hEx := exists_printed_colimitPreserving_extension_of_isPresentable S hD g
      ColimitPreservingHomotopyClass.mk hEx.choose hEx.choose_spec.1)
    (fun g₁ g₂ hg ↦ by
      apply Quotient.sound
      let h₁ := exists_printed_colimitPreserving_extension_of_isPresentable S hD g₁
      let h₂ := exists_printed_colimitPreserving_extension_of_isPresentable S hD g₂
      exact areHomotopic_of_printedYoneda_comp_of_isPresentable S hD
        h₁.choose_spec.1 h₂.choose_spec.1
        (h₁.choose_spec.2.trans (hg.trans h₂.choose_spec.2.symm)))
  left_inv := by
    intro F
    refine Quotient.inductionOn F fun ⟨F, hF⟩ ↦ ?_
    apply Quotient.sound
    let hEx := exists_printed_colimitPreserving_extension_of_isPresentable S hD
      (printedYonedaEmbedding S ≫ F)
    exact areHomotopic_of_printedYoneda_comp_of_isPresentable S hD
      hEx.choose_spec.1 hF hEx.choose_spec.2
  right_inv := by
    intro g
    refine Quotient.inductionOn g fun g ↦ ?_
    apply Quotient.sound
    exact (exists_printed_colimitPreserving_extension_of_isPresentable S hD g).choose_spec.2

@[simp]
theorem printedYonedaHomotopyEquiv_apply (S : SSet.{u}) {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (F : printedPresheaves S ⟶ D)
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F) :
    printedYonedaHomotopyEquiv S D hD (ColimitPreservingHomotopyClass.mk F hF) =
      FunctorHomotopyClass.mk (printedYonedaEmbedding S ≫ F) := rfl

end

end HigherToposTheory.PresheafPresentabilityUniversal
