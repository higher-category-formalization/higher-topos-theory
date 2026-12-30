module

public import HigherToposTheory.Chapter5.CartesianSectionColimits
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.ReflectiveCartesianSections
public import HigherToposTheory.Chapter6.FilteredToposEvaluation
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.CartesianVerticalCancellation
import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
import HigherToposTheory.Chapter3.MarkedStrongHomotopy
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter5.SmallInnerHornMaps
import all HigherToposTheory.Chapter5.Localizations
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation

/-!
# Presentable fibrations, section categories, and localization of Cartesian sections

Formalization of [HTT Proposition 5.5.3.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=489)
(April 9, 2017, printed p. 471):

> Let `p : X ⟶ S` be a presentable fibration, where `S` is a small simplicial set. Then:
> (1) The ∞-category `𝒞 = Map_S(S, X)` (`sectionSpace p (𝟙 S)`) of sections of `p` is presentable.
> (2) The full subcategory `𝒞₀ ⊆ 𝒞` (`cartesianSections p`) spanned by Cartesian sections of `p`
>     is an accessible localization of `𝒞`.

## Proved results

All declarations are cleanly scoped inside `HigherToposTheory.PresentableSectionLocalization`:

1. **Presentable fibrations (`IsPresentableFibration`)**: scoped HTT Definition 5.5.3.2
   (Cartesian and coCartesian fibration with presentable strict fibers) and pullback stability
   (`IsPresentableFibration.pullback`).
2. **Unconditional local smallness of section spaces (`isLocallySmallQuasicategory_sectionSpace`)**:
   for any Cartesian fibration `p : X ⟶ S` over a `u`-small simplicial set `S` whose strict fibers
   are locally `u`-small, `sectionSpace p (𝟙 S)` (and hence `cartesianSections p`) is locally
   `u`-small.
3. **Unconditional small colimits and limits of section spaces**:
   `admitsSmallColimits_sectionSpace` and `preservesSmallColimits_strictFiberSectionEvaluation`
   (from HTT Proposition 5.1.2.2), together with their duals `admitsSmallLimits_sectionSpace` and
   `preservesSmallLimits_strictFiberSectionEvaluation` for coCartesian fibrations.
4. **Base-change and edge restriction functors `θ_e = edgeRestriction p e`**:
   for any edge `e : Δ[1] ⟶ S`, `edgeRestriction p e : sectionSpace p (𝟙 S) ⟶
   sectionSpace (pullback.snd p e) (𝟙 Δ[1])` intertwines fiber evaluation strictly
   (`sectionSpaceBaseChange_eval`), preserves all small colimits (`preservesSmallColimits_edgeRestriction`)
   and all fiberwise-admitted limits (`preservesLimitDiagram_sectionSpaceBaseChange`,
   `preservesSmallLimits_edgeRestriction`), and satisfies the exact preimage and edge-intersection
   identities:
   - `edgeCartesianSections p e = (cartesianSections (pullback.snd p e)).preimage (edgeRestriction p e)`
   - `cartesianSections p = ⨅ e : (Δ[1] ⟶ S), edgeCartesianSections p e`
   where the edge index type is `u`-small (`small_edges_of_small`).
5. **Unconditional interval, simplex, and point base cases**:
   - Over `S = Δ[n]`, evaluation at the terminal vertex `Fin.last n` is a trivial Kan fibration
     (`trivialKanFibrations_cartesianSectionsEvaluation_last`), so `cartesianSections p` is
     presentable (`isPresentableQuasicategory_cartesianSections_stdSimplex`).
   - Over `S = Δ[1]`, `cartesianSections p` is unconditionally a strongly reflective (reflective,
     replete, presentable) subcategory of `sectionSpace p (𝟙 Δ[1])`
     (`isStronglyReflectiveSubcategory_cartesianSections_interval`), combining HTT Lemma 5.5.3.16
     with terminal evaluation at `1`.
   - Over `S = Δ[0]`, both Clauses (1) and (2) hold unconditionally
     (`isPresentableQuasicategory_sectionSpace_point`,
     `isStronglyReflectiveSubcategory_cartesianSections_point`).
6. **Assembly of HTT Proposition 5.5.3.17 (`proposition_5_5_3_17_of_upstream`)**:
   combines all unconditional ingredients above with the upstream premises not yet mounted on
   `origin/main`: accessibility of section spaces (HTT Corollary 5.4.7.17), existence of a left
   adjoint to each edge restriction `θ_e` (HTT Corollary 5.5.2.9, from preservation of small limits
   and accessibility), preimage stability of strongly reflective subcategories under right adjoints
   between presentable ∞-categories (HTT Lemma 5.5.4.17), and small-intersection stability
   (HTT Lemma 5.5.4.18). Note that `IsStronglyReflectiveSubcategory` encodes the equivalent
   presentable-subcategory description on p. 483 ("Equivalently, …"); its comparison with
   "accessible localization" is not yet on `main`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.PresentableSectionLocalization

noncomputable section

/-! ### Section 1: Scoped presentable fibrations and pullback stability -/

/-- **HTT Definition 5.5.3.2** (scoped for Proposition 5.5.3.17).
A map `p : X ⟶ S` of simplicial sets is a presentable fibration (at smallness universe `u`)
if it is both a Cartesian fibration and a coCartesian fibration, and every strict fiber
`X ×_S {s}` is a presentable ∞-category (`IsPresentableQuasicategory.{u, v}`). -/
structure IsPresentableFibration {X S : SSet.{v}} (p : X ⟶ S) : Prop where
  /-- `p` is a Cartesian fibration. -/
  isCartesian : IsCartesianFibration p
  /-- `p` is a coCartesian fibration. -/
  isCocartesian : IsCocartesianFibration p
  /-- Every strict fiber is a presentable ∞-category at smallness universe `u`. -/
  fiberPresentable : ∀ s : S _⦋0⦌,
    IsPresentableQuasicategory.{u, v} (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s))

private theorem quasicategory_of_iso' {X Y : SSet.{v}} (e : X ≅ Y) [Y.Quasicategory] :
    X.Quasicategory := by
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso e.hom)
  exact SSet.quasicategory_of_innerFibration e.hom

/-- Every strict fiber of a Cartesian fibration is a quasicategory. -/
theorem quasicategory_strictFiber_of_isCartesianFibration {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (s : S _⦋0⦌) :
    (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)).Quasicategory := by
  let : InnerFibration p := hp.innerFibration
  exact SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const s))

/-- The section space of any Cartesian fibration is a quasicategory. -/
theorem quasicategory_sectionSpace_of_isCartesianFibration {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) :
    (sectionSpace p (𝟙 S)).Quasicategory := by
  let : InnerFibration p := hp.innerFibration
  exact SSet.quasicategory_of_innerFibration
    (pullback.snd ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S)))

/-- The full subcategory of Cartesian sections of any Cartesian fibration is a quasicategory. -/
theorem quasicategory_cartesianSections_of_isCartesianFibration {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) :
    (cartesianSections p : SSet.{v}).Quasicategory := by
  let : (sectionSpace p (𝟙 S)).Quasicategory := quasicategory_sectionSpace_of_isCartesianFibration hp
  infer_instance

/-- Every strict fiber of a presentable fibration is a quasicategory. -/
theorem IsPresentableFibration.quasicategory_strictFiber {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, v} p) (s : S _⦋0⦌) :
    (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)).Quasicategory :=
  quasicategory_strictFiber_of_isCartesianFibration hp.isCartesian s

/-- The section space of a presentable fibration is a quasicategory. -/
theorem IsPresentableFibration.quasicategory_sectionSpace {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, v} p) :
    (sectionSpace p (𝟙 S)).Quasicategory :=
  quasicategory_sectionSpace_of_isCartesianFibration hp.isCartesian

/-- The full subcategory of Cartesian sections of a presentable fibration is a quasicategory. -/
theorem IsPresentableFibration.quasicategory_cartesianSections {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, v} p) :
    (cartesianSections p : SSet.{v}).Quasicategory :=
  quasicategory_cartesianSections_of_isCartesianFibration hp.isCartesian

private theorem isCocartesianFibration_of_isPullback' {X' X S' S : SSet.{v}}
    {f : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {q : S' ⟶ S}
    (pb : IsPullback f p' p q) (hp : IsCocartesianFibration p) :
    IsCocartesianFibration p' :=
  (isCocartesianFibration_iff_shared p').2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback pb
      ((isCocartesianFibration_iff_shared p).1 hp))

/-- Pullback stability of presentable fibrations along any simplicial map `i : S' ⟶ S`. -/
theorem IsPresentableFibration.pullback {X S S' : SSet.{v}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, v} p) (i : S' ⟶ S) :
    IsPresentableFibration.{u, v} (Limits.pullback.snd p i) where
  isCartesian := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p i) hp.isCartesian
  isCocartesian := isCocartesianFibration_of_isPullback' (IsPullback.of_hasPullback p i) hp.isCocartesian
  fiberPresentable s' := by
    let p' := Limits.pullback.snd p i
    have hp' : IsCartesianFibration p' :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p i) hp.isCartesian
    let : (Limits.pullback p' (SSet.const (X := (Δ[0] : SSet.{v})) s')).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration hp' s'
    let : (Limits.pullback p (SSet.const (X := (Δ[0] : SSet.{v})) (i.app (op ⦋0⦌) s'))).Quasicategory :=
      hp.quasicategory_strictFiber (i.app (op ⦋0⦌) s')
    exact (hp.fiberPresentable (i.app (op ⦋0⦌) s')).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (strictFiberPullbackIso p i s').inv)

/-! ### Section 2: Unconditional local smallness of section spaces -/

section LocalSmallness

private theorem small_stdSimplex' (n : SimplexCategory) :
    FunctorToTypes.Small.{u} (SSet.stdSimplex.{v}.obj n) := by
  intro d
  let : Finite ((SSet.stdSimplex.{v}.obj n).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

private theorem small_subcomplexRange {X C : SSet.{v}}
    (hX : FunctorToTypes.Small.{u} X) (f : X ⟶ C) :
    FunctorToTypes.Small.{u} (Subcomplex.range f).toSSet := by
  intro d
  let := hX d
  exact small_range (f.app d)

private theorem small_subcomplexUnion {C : SSet.{v}} {I : Type w} [Small.{u} I]
    (A : I → C.Subcomplex) (h : ∀ i, FunctorToTypes.Small.{u} (A i).toSSet) :
    FunctorToTypes.Small.{u} (⨆ i, A i).toSSet := by
  intro d
  let (i : I) := h i d
  refine small_of_surjective (f := fun z : Σ i, (A i).toSSet.obj d ↦
    ⟨z.2.val, (le_iSup A z.1) _ z.2.property⟩) ?_
  rintro ⟨x, hx⟩
  change x ∈ (⨆ i, A i).obj d at hx
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩

private theorem small_subcomplexSup {C : SSet.{v}} {A B : C.Subcomplex}
    (hA : FunctorToTypes.Small.{u} A.toSSet) (hB : FunctorToTypes.Small.{u} B.toSSet) :
    FunctorToTypes.Small.{u} (A ⊔ B).toSSet := by
  rw [← show (⨆ b : Bool, cond b A B) = A ⊔ B by simp [iSup_bool_eq]]
  exact small_subcomplexUnion.{u, v, 0} _ fun b ↦ Bool.rec hB hA b

private theorem small_tensor {A B : SSet.{v}}
    (hA : FunctorToTypes.Small.{u} A) (hB : FunctorToTypes.Small.{u} B) :
    FunctorToTypes.Small.{u} (A ⊗ B) := by
  intro d
  let := hA d
  let := hB d
  exact inferInstanceAs (Small.{u} (A.obj d × B.obj d))

private theorem small_terminalAugmentation {A : SSet.{v}} (h : FunctorToTypes.Small.{u} A)
    (d : AugmentedSimplexCategoryᵒᵖ) :
    Small.{u} ((terminalAugmentation.obj A).obj d) := by
  rcases d with ⟨d⟩
  induction d using WithInitial.rec with
  | star =>
    rw [terminalAugmentation_empty]
    infer_instance
  | of s =>
    rw [terminalAugmentation_obj_of]
    exact h (op s)

private theorem small_join {A B : SSet.{v}}
    (hA : FunctorToTypes.Small.{u} A) (hB : FunctorToTypes.Small.{u} B) :
    FunctorToTypes.Small.{u} (simplicialJoin A B) := by
  intro d
  let (_j : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1)) :
      Small.{u} (simplicialJoinCutTerms A B d _j) := by
    change Small.{u} ((terminalAugmentation.obj A).obj _ × (terminalAugmentation.obj B).obj _)
    exact @small_prod.{u, v, v} _ _ (small_terminalAugmentation hA _) (small_terminalAugmentation hB _)
  exact small_of_surjective (simplicialJoinDegreeEquiv A B d).surjective

private theorem small_rightMappingSpace {C : SSet.{v}}
    (hC : FunctorToTypes.Small.{u} C) (x y : C _⦋0⦌) :
    FunctorToTypes.Small.{u} (rightMappingSpace x y) := by
  intro d
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let := hC (op ⦋n + 1⦌)
    exact small_of_injective
      (f := fun t ↦ SSet.yonedaEquiv ((rightMappingSpaceStdSimplexEquiv x y n)
        (SSet.yonedaEquiv.symm t)).val)
      (fun _ _ hab ↦ SSet.yonedaEquiv.symm.injective
        ((rightMappingSpaceStdSimplexEquiv x y n).injective
          (Subtype.ext (SSet.yonedaEquiv.injective hab))))

private theorem small_hom_of_finite {K X : SSet.{v}} [K.Finite]
    (hX : FunctorToTypes.Small.{u} X) : Small.{u} (K ⟶ X) := by
  have : Small.{u} K.N := inferInstance
  have (n : ℕ) : Small.{u} (X _⦋n⦌) := hX (op ⦋n⦌)
  refine small_of_injective
    (f := fun (f : K ⟶ X) (z : K.N) ↦ (⟨z.dim, f.app _ z.simplex⟩ : Σ n : ℕ, X _⦋n⦌)) ?_
  intro a b hab
  ext d x
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    obtain ⟨m, α, _, y, rfl⟩ := K.exists_nonDegenerate x
    let z : K.N := SSet.N.mk y.1 y.2
    have h := congrFun hab z
    have hy : a.app (op ⦋m⦌) y.1 = b.app (op ⦋m⦌) y.1 := eq_of_heq (Sigma.mk.inj h).2
    change a.app _ (K.map α.op y.1) = b.app _ (K.map α.op y.1)
    rw [a.naturality_apply, b.naturality_apply, hy]

private theorem small_sectionSpace {X S : SSet.{v}} (p : X ⟶ S)
    (hX : FunctorToTypes.Small.{u} X) (hS : FunctorToTypes.Small.{u} S) :
    FunctorToTypes.Small.{u} (sectionSpace p (𝟙 S)) := by
  intro d
  let T := SSet.stdSimplex.{v}.obj d.unop
  let hT : FunctorToTypes.Small.{u} T := small_stdSimplex' d.unop
  have (e : SimplexCategoryᵒᵖ) : Small.{u} ((S ⊗ T).obj e) := small_tensor hS hT e
  have (e : SimplexCategoryᵒᵖ) : Small.{u} (X.obj e) := hX e
  let φ : (sectionSpace p (𝟙 S)).obj d → ((e : SimplexCategoryᵒᵖ) → (S ⊗ T).obj e → X.obj e) :=
    fun s e ↦ (sectionSpaceHomEquiv p (𝟙 S) T (SSet.yonedaEquiv.symm s)).val.app e
  refine small_of_injective (f := φ) fun s t h ↦ ?_
  apply SSet.yonedaEquiv.symm.injective
  apply (sectionSpaceHomEquiv p (𝟙 S) T).injective
  apply Subtype.ext
  apply SSet.hom_ext
  intro e
  apply ConcreteCategory.hom_ext
  exact congrFun (congrFun h e)

private abbrev fullSubcomplexOfVertices {X : SSet.{v}} (V : Set (X _⦋0⦌)) : X.Subcomplex :=
  fullSubcategory X (fun z ↦ HomotopyCategory.objEquiv z ∈ V)

private theorem mem_fullSubcomplexOfVertices_zero {X : SSet.{v}} (V : Set (X _⦋0⦌))
    (x : X _⦋0⦌) : x ∈ (fullSubcomplexOfVertices V).obj (op ⦋0⦌) ↔ x ∈ V :=
  mem_fullSubcategory_obj_zero _ x

private theorem range_le_fullSubcomplexOfVertices {K X : SSet.{v}} (V : Set (X _⦋0⦌))
    (f : K ⟶ X) (hf : ∀ v : K _⦋0⦌, f.app (op ⦋0⦌) v ∈ V) :
    Subcomplex.range f ≤ fullSubcomplexOfVertices V :=
  range_le_fullSubcategory_of_vertices _ f fun v ↦ hf v

private theorem vertex_mem_horn_of_two_le {n : ℕ} (i : Fin (n + 3))
    (v : (Δ[n + 2] : SSet.{v}) _⦋0⦌) :
    v ∈ (horn (n + 2) i).obj (op ⦋0⦌) := by
  let j : Fin (n + 3) := stdSimplex.obj₀Equiv v
  have hj_ne : ∃ k : Fin (n + 3), k ≠ i ∧ k ≠ j := by
    by_cases hji : j = i
    · rw [hji]
      by_cases hi0 : i = 0
      · exact ⟨Fin.last (n + 2), by rw [hi0]; exact Fin.last_pos.ne',
          by rw [hi0]; exact Fin.last_pos.ne'⟩
      · exact ⟨0, Ne.symm hi0, Ne.symm hi0⟩
    · by_cases hj0 : j = 0
      · by_cases hiL : i = Fin.last (n + 2)
        · exact ⟨⟨1, by omega⟩,
            by rw [hiL]; intro h; exact absurd (congrArg Fin.val h) (by simp),
            by rw [hj0]; intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
        · exact ⟨Fin.last (n + 2), Ne.symm hiL, by rw [hj0]; exact Fin.last_pos.ne'⟩
      · by_cases hi0 : i = 0
        · by_cases hjL : j = Fin.last (n + 2)
          · exact ⟨⟨1, by omega⟩,
              by rw [hi0]; intro h; exact absurd (congrArg Fin.val h) (by simp),
              by rw [hjL]; intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
          · exact ⟨Fin.last (n + 2), by rw [hi0]; exact Fin.last_pos.ne', Ne.symm hjL⟩
        · exact ⟨0, Ne.symm hi0, Ne.symm hj0⟩
  obtain ⟨k, hki, hkj⟩ := hj_ne
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Ne.symm hkj)
  have hface : stdSimplex.δ k ≫ 𝟙 _ =
      (SSet.yonedaEquiv.symm (SSet.horn.face i k hki)) ≫ (horn (n + 2) i).ι := by
    rw [Category.comp_id]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  let w : (Δ[n + 1] : SSet.{v}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm j'
  have hv_eq : ((SSet.yonedaEquiv.symm (SSet.horn.face i k hki)) ≫ (horn (n + 2) i).ι).app
      (op ⦋0⦌) w = v := by
    rw [← hface, Category.comp_id]
    apply stdSimplex.obj₀Equiv.injective
    change k.succAbove j' = j
    exact hj'
  rw [← hv_eq]
  exact ((SSet.yonedaEquiv.symm (SSet.horn.face i k hki)).app (op ⦋0⦌) w).property

private theorem fullSubcomplex_innerFibration {X S : SSet.{v}} {p : X ⟶ S} [InnerFibration p]
    (V : Set (X _⦋0⦌)) :
    InnerFibration ((fullSubcomplexOfVertices V).ι ≫ p) := by
  let Ysub := fullSubcomplexOfVertices V
  apply (innerFibration_iff _).2
  rintro _ _ _ @⟨n, i, h0, hi⟩
  constructor
  intro d b sq
  have sqX : CommSq (d ≫ Ysub.ι) (horn (n + 2) i).ι p b :=
    ⟨by simpa only [Category.assoc] using sq.w⟩
  obtain ⟨l⟩ := ((mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions h0 hi)).sq_hasLift sqX).exists_lift
  have hl : Subcomplex.range l.l ≤ Ysub := by
    apply range_le_fullSubcomplexOfVertices
    intro v
    let v' : (horn (n + 2) i : SSet.{v}) _⦋0⦌ := ⟨v, vertex_mem_horn_of_two_le i v⟩
    have hv_eq : l.l.app (op ⦋0⦌) v = (d ≫ Ysub.ι).app (op ⦋0⦌) v' :=
      ConcreteCategory.congr_hom (congr_app l.fac_left (op ⦋0⦌)) v'
    rw [hv_eq]
    exact (mem_fullSubcomplexOfVertices_zero V _).1 (d.app (op ⦋0⦌) v').property
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hl, ?_, ?_⟩
  · apply (cancel_mono Ysub.ι).1; rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
  · change Subcomplex.lift l.l hl ≫ Ysub.ι ≫ p = b
    rw [← Category.assoc, Subcomplex.lift_ι, l.fac_right]

private theorem fullSubcomplex_isCartesianEdge_of_ambient {X S : SSet.{v}} {p : X ⟶ S}
    (V : Set (X _⦋0⦌)) {e : (Δ[1] : SSet.{v}) ⟶ (fullSubcomplexOfVertices V).toSSet}
    (he : IsCartesianEdge p (e ≫ (fullSubcomplexOfVertices V).ι)) :
    IsCartesianEdge ((fullSubcomplexOfVertices V).ι ≫ p) e := by
  let Ysub := fullSubcomplexOfVertices V
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n d b sq hlast
  have sqX : CommSq (d ≫ Ysub.ι) (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p b :=
    ⟨by simpa only [Category.assoc] using sq.w⟩
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p _).1 he n sqX
    (by rw [← Category.assoc, hlast])).exists_lift
  have hl : Subcomplex.range l.l ≤ Ysub := by
    apply range_le_fullSubcomplexOfVertices
    intro v
    let v' : (horn (0 + n + 2) (Fin.last (0 + n + 2)) : SSet.{v}) _⦋0⦌ :=
      ⟨v, vertex_mem_horn_of_two_le (Fin.last (0 + n + 2)) v⟩
    have hv_eq : l.l.app (op ⦋0⦌) v = (d ≫ Ysub.ι).app (op ⦋0⦌) v' :=
      ConcreteCategory.congr_hom (congr_app l.fac_left (op ⦋0⦌)) v'
    rw [hv_eq]
    exact (mem_fullSubcomplexOfVertices_zero V _).1 (d.app (op ⦋0⦌) v').property
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hl, ?_, ?_⟩
  · apply (cancel_mono Ysub.ι).1; rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
  · change Subcomplex.lift l.l hl ≫ Ysub.ι ≫ p = b
    rw [← Category.assoc, Subcomplex.lift_ι, l.fac_right]

/-- Closure of a `u`-small set of vertices in `X` under chosen `p`-Cartesian lifts along edges of `S`. -/
private def cartesianVertexStage {X S : SSet.{v}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (V₀ : Set (X _⦋0⦌)) (n : ℕ) : Set (X _⦋0⦌) :=
  match n with
  | 0 => V₀
  | n + 1 =>
    let W := cartesianVertexStage hp V₀ n
    W ∪ Set.range fun req : (Σ (b : (Δ[1] : SSet.{v}) ⟶ S) (y : W),
        { _h : SSet.const y.val ≫ p = stdSimplex.δ 0 ≫ b // True }) ↦
      (hp.2 req.1 (SSet.const req.2.1.val) req.2.2.1).choose.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)

private theorem cartesianVertexStage_small {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (hS : FunctorToTypes.Small.{u} S)
    {V₀ : Set (X _⦋0⦌)} [Small.{u} V₀] (n : ℕ) :
    Small.{u} (cartesianVertexStage hp V₀ n) := by
  induction n with
  | zero => exact (inferInstance : Small.{u} V₀)
  | succ n ih =>
    have : Small.{u} (cartesianVertexStage hp V₀ n) := ih
    have : Small.{u} (S _⦋1⦌) := hS (op ⦋1⦌)
    have : Small.{u} ((Δ[1] : SSet.{v}) ⟶ S) :=
      small_of_injective SSet.yonedaEquiv.injective
    have (b : (Δ[1] : SSet.{v}) ⟶ S) (y : cartesianVertexStage hp V₀ n) :
        Small.{u} { _h : SSet.const y.val ≫ p = stdSimplex.δ 0 ≫ b // True } :=
      inferInstance
    dsimp only [cartesianVertexStage]
    exact small_union _ _

private theorem cartesianVertexClosure_isCartesian {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (V₀ : Set (X _⦋0⦌)) :
    let V := ⋃ n, cartesianVertexStage hp V₀ n
    let Y := fullSubcomplexOfVertices V
    IsCartesianFibration (Y.ι ≫ p) ∧
      ∀ e : (Δ[1] : SSet.{v}) ⟶ Y.toSSet,
        IsCartesianEdge (Y.ι ≫ p) e → IsCartesianEdge p (e ≫ Y.ι) := by
  dsimp only
  let V := ⋃ n, cartesianVertexStage hp V₀ n
  let Y := fullSubcomplexOfVertices V
  let : InnerFibration p := hp.innerFibration
  have hInner : InnerFibration (Y.ι ≫ p) := fullSubcomplex_innerFibration V
  have hLift : ∀ (b : (Δ[1] : SSet.{v}) ⟶ S) (y : (Δ[0] : SSet.{v}) ⟶ Y.toSSet),
      y ≫ (Y.ι ≫ p) = stdSimplex.δ 0 ≫ b →
      ∃ e : (Δ[1] : SSet.{v}) ⟶ Y.toSSet,
        stdSimplex.δ 0 ≫ e = y ∧ e ≫ (Y.ι ≫ p) = b ∧ IsCartesianEdge p (e ≫ Y.ι) := by
    intro b y hy
    let y₀ : Y.toSSet _⦋0⦌ := SSet.yonedaEquiv y
    have hy_const : y ≫ Y.ι = SSet.const y₀.val := by
      have h0 : y = SSet.const y₀ := by
        rw [← SSet.yonedaEquiv_symm_zero]; exact (Equiv.symm_apply_apply _ _).symm
      rw [h0, SSet.const_comp]; rfl
    have hyV : y₀.val ∈ V := (mem_fullSubcomplexOfVertices_zero V _).1 y₀.property
    obtain ⟨n, hyn⟩ := Set.mem_iUnion.1 hyV
    have hy_base : SSet.const y₀.val ≫ p = stdSimplex.δ 0 ≫ b := by
      rw [← hy_const, Category.assoc]; exact hy
    let req : Σ (b : (Δ[1] : SSet.{v}) ⟶ S) (w : cartesianVertexStage hp V₀ n),
        { _h : SSet.const w.val ≫ p = stdSimplex.δ 0 ≫ b // True } :=
      ⟨b, ⟨y₀.val, hyn⟩, ⟨hy_base, trivial⟩⟩
    let eX := (hp.2 req.1 (SSet.const req.2.1.val) req.2.2.1).choose
    have heX := (hp.2 req.1 (SSet.const req.2.1.val) req.2.2.1).choose_spec
    have heX_range : Subcomplex.range eX ≤ Y := by
      apply range_le_fullSubcomplexOfVertices
      intro v
      have hv : v = stdSimplex.obj₀Equiv.symm 0 ∨ v = stdSimplex.obj₀Equiv.symm 1 := by
        match h : stdSimplex.obj₀Equiv v with
        | 0 => left; rw [← h, Equiv.symm_apply_apply]
        | 1 => right; rw [← h, Equiv.symm_apply_apply]
      rcases hv with rfl | rfl
      · exact Set.mem_iUnion.2 ⟨n + 1, Or.inr ⟨req, rfl⟩⟩
      · have h1 : eX.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y₀.val := by
          have hc : stdSimplex.δ 0 ≫ eX = SSet.const y₀.val := heX.1
          have hc' := congrArg SSet.yonedaEquiv hc
          simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hc'
        rw [h1]
        exact hyV
    refine ⟨Subcomplex.lift eX heX_range, ?_, ?_, ?_⟩
    · apply (cancel_mono Y.ι).1; rw [Category.assoc, Subcomplex.lift_ι, heX.1, hy_const]
    · rw [← Category.assoc, Subcomplex.lift_ι, heX.2.1]
    · rw [Subcomplex.lift_ι]; exact heX.2.2
  have hCart : IsCartesianFibration (Y.ι ≫ p) := by
    refine ⟨hInner, fun b y hy ↦ ?_⟩
    obtain ⟨e, ht, hb, he⟩ := hLift b y hy
    exact ⟨e, ht, hb, fullSubcomplex_isCartesianEdge_of_ambient V he⟩
  refine ⟨hCart, fun e he ↦ ?_⟩
  apply hCart.isCartesianEdge_comp_of_forall_exists hp (F := Y.ι) (G := 𝟙 S) (by simp) ?_ he
  intro y b hy
  obtain ⟨a, ht, hb, ha⟩ := hLift b y (by simpa only [Category.comp_id] using hy)
  exact ⟨a, ht, hb, fullSubcomplex_isCartesianEdge_of_ambient V ha, ha⟩

private structure LocalMappingModel (X : SSet.{v}) where
  smallModel : SSet.{v}
  isSmall : FunctorToTypes.Small.{u} smallModel
  inclusion : smallModel ⟶ X
  retraction : X ⟶ smallModel
  rightHomotopy : SSet.Homotopy (retraction ≫ inclusion) (𝟙 X)

private theorem geometricEquivalence_iff_homotopyInverse' {X Y : SSet.{v}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences f ↔ HasSimplicialHomotopyInverse f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan f)

private def chooseLocalMappingModel {X : SSet.{v}} [X.KanComplex]
    (h : IsEssentiallySmallSpace.{u, v} X) : LocalMappingModel.{u, v} X :=
  Classical.choice (by
    obtain ⟨K, hs, hKan, f, hf⟩ := h
    let : K.KanComplex := hKan
    obtain ⟨g, _, ⟨G⟩⟩ := (geometricEquivalence_iff_homotopyInverse' f).1 hf
    exact ⟨⟨K, hs, f, g, G⟩⟩)

private theorem factorAlongMono' {T X Y : SSet.{v}} (f : T ⟶ Y) (m : X ⟶ Y) [Mono m]
    (h : ∀ d (t : T.obj d), ∃ x : X.obj d, m.app d x = f.app d t) :
    ∃ g : T ⟶ X, g ≫ m = f := by
  classical
  let g : T ⟶ X :=
    { app := fun d ↦ ↾fun t ↦ (h d t).choose
      naturality := fun d e α ↦ by
        ext t
        let : Mono (m.app e) := (NatTrans.mono_iff_mono_app m).mp inferInstance e
        apply CategoryTheory.injective_of_mono (m.app e)
        change m.app e (h e (T.map α t)).choose = m.app e (X.map α (h d t).choose)
        rw [(h e (T.map α t)).choose_spec, NatTrans.naturality_apply f α,
          NatTrans.naturality_apply m α, (h d t).choose_spec] }
  exact ⟨g, by ext d t; exact (h d t).choose_spec⟩

private theorem homotopyInverseOfIsoSquare' {A A' B B' : SSet.{v}}
    [A.KanComplex] [A'.KanComplex] [B.KanComplex] [B'.KanComplex]
    (f : A ⟶ B) (g : A' ⟶ B') (a : A ≅ A') (b : B ≅ B')
    (h : f ≫ b.hom = a.hom ≫ g) (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse g := by
  let K := toKanHomotopyCategory.{v}
  let : IsIso (K.map f) := (isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf
  have hh : K.map f ≫ K.map b.hom = K.map a.hom ≫ K.map g := by
    simpa only [Functor.map_comp] using congrArg (fun j ↦ K.map j) h
  have : IsIso (K.map a.hom ≫ K.map g) := hh ▸ IsIso.comp_isIso
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan g).1
    (IsIso.of_isIso_comp_left (K.map a.hom) (K.map g))

private theorem rightMappingInverse_iff_shared' {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (x y : X _⦋0⦌) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) ↔
      HasSimplicialHomotopyInverse (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) := by
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace x' y').KanComplex := rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x' y').KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let a := rightMappingSpaceIso x y
  let b := rightMappingSpaceIso x' y'
  have h := rightMappingSpaceIso_naturality f x y
  refine ⟨homotopyInverseOfIsoSquare' _ _ a b h, homotopyInverseOfIsoSquare' _ _ a.symm b.symm ?_⟩
  apply (cancel_mono b.hom).1
  change (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y ≫ b.inv) ≫ b.hom =
    (a.inv ≫ rightMappingSpaceMap f x y) ≫ b.hom
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change _ = a.inv ≫ (rightMappingSpaceMap f x y ≫ (rightMappingSpaceIso _ _).hom)
  rw [h]
  exact (Iso.inv_hom_id_assoc a _).symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a Cartesian fibration `q : Y ⟶ S` over a `u`-small base `S` whose vertex set `Y _⦋0⦌` is
`u`-small and whose strict fibers are locally `u`-small, there exists a `u`-small Cartesian
subfibration `B ⊆ Y` whose inclusion preserves Cartesian edges and is a categorical equivalence
on every strict fiber. -/
private theorem exists_smallCartesianFiberwiseEquivalence {Y S : SSet.{v}} {q : Y ⟶ S}
    (hq : IsCartesianFibration q) (hS : FunctorToTypes.Small.{u} S) [Small.{u} (Y _⦋0⦌)]
    (hFibLoc : ∀ s : S _⦋0⦌,
      IsLocallySmallQuasicategory.{u, v} (pullback q (SSet.const (X := (Δ[0] : SSet.{v})) s))) :
    ∃ B : Y.Subcomplex,
      FunctorToTypes.Small.{u} B.toSSet ∧
      IsCartesianFibration (B.ι ≫ q) ∧
      (∀ e : (Δ[1] : SSet.{v}) ⟶ B.toSSet,
        IsCartesianEdge (B.ι ≫ q) e → IsCartesianEdge q (e ≫ B.ι)) ∧
      ∀ s : S _⦋0⦌, SimplicialMap.IsCategoricalEquivalence
        (baseChangeMap (r := B.ι) (q := q) rfl (SSet.const (X := (Δ[0] : SSet.{v})) s)) := by
  let : InnerFibration q := hq.innerFibration
  let fib (s : S _⦋0⦌) : SSet.{v} := pullback q (SSet.const (X := (Δ[0] : SSet.{v})) s)
  let : ∀ s : S _⦋0⦌, (fib s).Quasicategory :=
    fun s ↦ quasicategory_strictFiber_of_isCartesianFibration hq s
  let πFib (s : S _⦋0⦌) : fib s ⟶ Y := pullback.fst q (SSet.const s)
  have hMonoπ (s : S _⦋0⦌) : Mono (πFib s) := by
    have : ∀ d, Mono ((SSet.const (X := (Δ[0] : SSet.{v})) s).app d) := fun d ↦
      (mono_iff_injective _).2 fun a b _ ↦ by
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        exact Subsingleton.elim (α := Fin 1) _ _
    have : Mono (SSet.const (X := (Δ[0] : SSet.{v})) s) := NatTrans.mono_of_mono_app _
    exact pullback.fst_of_mono
  have (s : S _⦋0⦌) : Mono (πFib s) := hMonoπ s
  have (s : S _⦋0⦌) : Small.{u} ((fib s) _⦋0⦌) :=
    small_of_injective (f := (πFib s).app (op ⦋0⦌))
      ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (hMonoπ s) (op ⦋0⦌)))
  let M (s : S _⦋0⦌) (a b : (fib s) _⦋0⦌) :
      LocalMappingModel.{u, v} (rightMappingSpace a b) :=
    @chooseLocalMappingModel _ (rightMappingSpace_kanComplex a b) (hFibLoc s a b)
  let InnerReq (A : Y.Subcomplex) :=
    Σ d : InnerHornMap A.toSSet, { b : Δ[d.1 + 2] ⟶ S //
      CommSq d.2.2 (horn (d.1 + 2) d.2.1.1).ι (A.ι ≫ q) b }
  let innerFill (A : Y.Subcomplex) (r : InnerReq A) :
      (CommSq.mk (show (r.1.2.2 ≫ A.ι) ≫ q = (horn (r.1.1 + 2) r.1.2.1.1).ι ≫ r.2.1 from
        by simpa only [Category.assoc] using r.2.2.w)).LiftStruct :=
    ((mem_innerFibrations q _ (horn_ι_mem_innerHornInclusions r.1.2.1.2.1 r.1.2.1.2.2)).sq_hasLift
      _).exists_lift.some
  let OuterReq (A : Y.Subcomplex) :=
    Σ n : ℕ, Σ d : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{v}) ⟶ A.toSSet,
      { b : Δ[0 + n + 2] ⟶ S //
        CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι (A.ι ≫ q) b ∧
        IsCartesianEdge q (lastOuterHornFinalEdge n ≫ d ≫ A.ι) }
  let outerFill (A : Y.Subcomplex) (r : OuterReq A) :
      (CommSq.mk (show (r.2.1 ≫ A.ι) ≫ q =
        (horn (0 + r.1 + 2) (Fin.last (0 + r.1 + 2))).ι ≫ r.2.2.1 from
        by simpa only [Category.assoc] using r.2.2.2.1.w)).LiftStruct :=
    (((isCartesianEdge_iff_hasLift_lastOuterHorn q _).1 r.2.2.2.2 r.1
      (CommSq.mk (by simpa only [Category.assoc] using r.2.2.2.1.w)) rfl)).exists_lift.some
  let CartReq (A : Y.Subcomplex) :=
    Σ b : (Δ[1] : SSet.{v}) ⟶ S, { y : (Δ[0] : SSet.{v}) ⟶ A.toSSet //
      y ≫ A.ι ≫ q = stdSimplex.δ 0 ≫ b }
  let cartLift (A : Y.Subcomplex) (r : CartReq A) :
      { e : (Δ[1] : SSet.{v}) ⟶ Y //
        stdSimplex.δ 0 ≫ e = r.2.1 ≫ A.ι ∧ e ≫ q = r.1 ∧ IsCartesianEdge q e } :=
    ⟨(hq.2 r.1 (r.2.1 ≫ A.ι) (by simpa only [Category.assoc] using r.2.2)).choose,
      (hq.2 r.1 (r.2.1 ≫ A.ι) (by simpa only [Category.assoc] using r.2.2)).choose_spec⟩
  let fibSub (A : Y.Subcomplex) (s : S _⦋0⦌) : (fib s).Subcomplex := A.preimage (πFib s)
  let homRange (A : Y.Subcomplex) (s : S _⦋0⦌) (a b : (fibSub A s).toSSet _⦋0⦌) : Y.Subcomplex :=
    Subcomplex.range
      ((rightMappingSpaceHomEquiv _ a.val b.val
        (rightMappingSpaceMap (fibSub A s).ι a b ▷ Δ[1] ≫
          (M s a.val b.val).rightHomotopy.h)).val ≫ πFib s)
  let initStage : Y.Subcomplex :=
    (⨆ y : Y _⦋0⦌, Subcomplex.range (SSet.const y : (Δ[0] : SSet.{v}) ⟶ Y)) ⊔
      (⨆ z : Σ s : S _⦋0⦌, (fib s) _⦋0⦌ × (fib s) _⦋0⦌,
        Subcomplex.range ((rightMappingSpaceHomEquiv _ z.2.1 z.2.2 (M z.1 z.2.1 z.2.2).inclusion).val ≫ πFib z.1))
  let step (A : Y.Subcomplex) : Y.Subcomplex :=
    A ⊔
      (⨆ r : InnerReq A, Subcomplex.range (innerFill A r).l) ⊔
      (⨆ r : OuterReq A, Subcomplex.range (outerFill A r).l) ⊔
      (⨆ r : CartReq A, Subcomplex.range (cartLift A r).1) ⊔
      (⨆ z : Σ s : S _⦋0⦌, (fibSub A s).toSSet _⦋0⦌ × (fibSub A s).toSSet _⦋0⦌,
        homRange A z.1 z.2.1 z.2.2)
  let stage : ℕ → Y.Subcomplex := Nat.rec initStage fun _ A ↦ step A
  have hMono : Monotone stage := monotone_nat_of_le_succ fun n ↦
    le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have hStageSmall (n : ℕ) : FunctorToTypes.Small.{u} (stage n).toSSet := by
    induction n with
    | zero =>
      have : Small.{u} (S _⦋0⦌) := hS (op ⦋0⦌)
      have : Small.{u} (Σ s : S _⦋0⦌, (fib s) _⦋0⦌ × (fib s) _⦋0⦌) := inferInstance
      refine small_subcomplexSup
        (small_subcomplexUnion.{u, v} _ fun y ↦ small_subcomplexRange (small_stdSimplex' ⦋0⦌) _)
        (small_subcomplexUnion.{u, v} _ fun z ↦
          small_subcomplexRange (small_join (M z.1 z.2.1 z.2.2).isSmall (small_stdSimplex' ⦋0⦌)) _)
    | succ n ih =>
      let A := stage n
      have : Small.{u} (S _⦋0⦌) := hS (op ⦋0⦌)
      have : Small.{u} (InnerHornMap A.toSSet) := by
        have (k : ℕ) (i : { i : Fin (k + 3) // 0 < i ∧ i < Fin.last (k + 2) }) :
            Small.{u} ((Λ[k + 2, i.val] : SSet.{v}) ⟶ A.toSSet) :=
          small_hom_of_finite ih
        infer_instance
      have : Small.{u} (InnerReq A) := by
        have (d : InnerHornMap A.toSSet) : Small.{u} (Δ[d.1 + 2] ⟶ S) := small_hom_of_finite hS
        infer_instance
      have : Small.{u} (OuterReq A) := by
        have (k : ℕ) : Small.{u} ((Λ[0 + k + 2, Fin.last (0 + k + 2)] : SSet.{v}) ⟶ A.toSSet) :=
          small_hom_of_finite ih
        have (k : ℕ) : Small.{u} ((Δ[0 + k + 2] : SSet.{v}) ⟶ S) := small_hom_of_finite hS
        infer_instance
      have : Small.{u} (CartReq A) := by
        have : Small.{u} ((Δ[1] : SSet.{v}) ⟶ S) := small_hom_of_finite hS
        have : Small.{u} ((Δ[0] : SSet.{v}) ⟶ A.toSSet) := small_hom_of_finite ih
        infer_instance
      have hFibSubSmall (s : S _⦋0⦌) : FunctorToTypes.Small.{u} (fibSub A s).toSSet := by
        intro d
        have : Small.{u} { x // x ∈ A.obj d } := ih d
        refine small_of_injective (f := fun x : (fibSub A s).toSSet.obj d ↦
          (⟨(πFib s).app d x.val, x.property⟩ : { x // x ∈ A.obj d })) fun a b hab ↦ ?_
        apply Subtype.ext
        exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 (hMonoπ s) d)
          (congrArg Subtype.val hab)
      have (s : S _⦋0⦌) : Small.{u} ((fibSub A s).toSSet _⦋0⦌) := hFibSubSmall s (op ⦋0⦌)
      have : Small.{u} (Σ s : S _⦋0⦌, (fibSub A s).toSSet _⦋0⦌ × (fibSub A s).toSSet _⦋0⦌) :=
        inferInstance
      refine small_subcomplexSup (small_subcomplexSup (small_subcomplexSup (small_subcomplexSup ih
        (small_subcomplexUnion.{u, v} _ fun r ↦ small_subcomplexRange (small_stdSimplex' ⦋r.1.1 + 2⦌) _))
        (small_subcomplexUnion.{u, v} _ fun r ↦ small_subcomplexRange (small_stdSimplex' ⦋0 + r.1 + 2⦌) _))
        (small_subcomplexUnion.{u, v} _ fun r ↦ small_subcomplexRange (small_stdSimplex' ⦋1⦌) _))
        (small_subcomplexUnion.{u, v} _ fun z ↦ small_subcomplexRange
          (small_join (small_tensor (small_rightMappingSpace (hFibSubSmall z.1) z.2.1 z.2.2)
            (small_stdSimplex' ⦋1⦌)) (small_stdSimplex' ⦋0⦌)) _)
  let B : Y.Subcomplex := ⨆ n, stage n
  have hBSmall : FunctorToTypes.Small.{u} B.toSSet := small_subcomplexUnion.{u, v, 0} stage hStageSmall
  have hFactor {K : SSet.{v}} [K.Finite] (f : K ⟶ B.toSSet) :
      ∃ (n : ℕ) (g : K ⟶ (stage n).toSSet), g ≫ (stage n).ι = f ≫ B.ι := by
    let c := Preorder.colimitCoconeOfIsLUB hMono.functor (isLUB_iSup (f := stage))
    let : Fact Cardinal.aleph0.{v}.IsRegular := Cardinal.fact_isRegular_aleph0
    let : IsCardinalFiltered ℕ Cardinal.aleph0.{v} :=
      (isCardinalFiltered_aleph0_iff ℕ).mpr inferInstance
    obtain ⟨n, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{v}
      (isColimitOfPreserves SSet.Subcomplex.toSSetFunctor c.isColimit) f
    change g ≫ Subcomplex.homOfLE (le_iSup stage n) = f at hg
    exact ⟨n, g, by rw [← hg, Category.assoc, SSet.Subcomplex.homOfLE_ι]; rfl⟩
  have hInnerB : InnerFibration (B.ι ≫ q) := by
    apply (innerFibration_iff _).2
    rintro _ _ _ @⟨n, i, h0, hi⟩
    constructor
    intro d b sq
    obtain ⟨m, f, hf⟩ := hFactor d
    let req : InnerReq (stage m) := ⟨⟨n, ⟨i, h0, hi⟩, f⟩, b,
      ⟨by rw [← Category.assoc, hf, Category.assoc]; exact sq.w⟩⟩
    let l := innerFill (stage m) req
    have hl : Subcomplex.range l.l ≤ B :=
      (le_iSup (fun r : InnerReq (stage m) ↦ Subcomplex.range (innerFill (stage m) r).l) req).trans
        (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_iSup stage (m + 1))))))
    refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hl, ?_, ?_⟩
    · apply (cancel_mono B.ι).1; rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]; exact hf
    · change Subcomplex.lift l.l hl ≫ B.ι ≫ q = b
      rw [← Category.assoc, Subcomplex.lift_ι, l.fac_right]
  have hRestrictCart (e : (Δ[1] : SSet.{v}) ⟶ B.toSSet) (he : IsCartesianEdge q (e ≫ B.ι)) :
      IsCartesianEdge (B.ι ≫ q) e := by
    apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
    intro n d b sq hlast
    obtain ⟨m, f, hf⟩ := hFactor d
    let req : OuterReq (stage m) := ⟨n, f, b,
      ⟨⟨by rw [← Category.assoc, hf, Category.assoc]; exact sq.w⟩,
        by rw [hf, ← Category.assoc, hlast]; exact he⟩⟩
    let l := outerFill (stage m) req
    have hl : Subcomplex.range l.l ≤ B :=
      (le_iSup (fun r : OuterReq (stage m) ↦ Subcomplex.range (outerFill (stage m) r).l) req).trans
        (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_iSup stage (m + 1)))))
    refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hl, ?_, ?_⟩
    · apply (cancel_mono B.ι).1; rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]; exact hf
    · change Subcomplex.lift l.l hl ≫ B.ι ≫ q = b
      rw [← Category.assoc, Subcomplex.lift_ι, l.fac_right]
  have hLifted (b : (Δ[1] : SSet.{v}) ⟶ S) (y : (Δ[0] : SSet.{v}) ⟶ B.toSSet)
      (h : y ≫ (B.ι ≫ q) = stdSimplex.δ 0 ≫ b) :
      ∃ e : (Δ[1] : SSet.{v}) ⟶ B.toSSet,
        stdSimplex.δ 0 ≫ e = y ∧ e ≫ (B.ι ≫ q) = b ∧ IsCartesianEdge q (e ≫ B.ι) := by
    obtain ⟨m, f, hf⟩ := hFactor y
    let req : CartReq (stage m) := ⟨b, f, by rw [← Category.assoc, hf, Category.assoc]; exact h⟩
    let l := cartLift (stage m) req
    have hl : Subcomplex.range l.1 ≤ B :=
      (le_iSup (fun r : CartReq (stage m) ↦ Subcomplex.range (cartLift (stage m) r).1) req).trans
        (le_sup_right.trans (le_sup_left.trans (le_iSup stage (m + 1))))
    refine ⟨Subcomplex.lift l.1 hl, ?_, ?_, ?_⟩
    · apply (cancel_mono B.ι).1; rw [Category.assoc, Subcomplex.lift_ι, l.2.1]; exact hf
    · rw [← Category.assoc, Subcomplex.lift_ι, l.2.2.1]
    · rw [Subcomplex.lift_ι]; exact l.2.2.2
  have hCartB : IsCartesianFibration (B.ι ≫ q) := by
    refine ⟨hInnerB, fun b y hy ↦ ?_⟩
    obtain ⟨e, ht, hb, he⟩ := hLifted b y hy
    exact ⟨e, ht, hb, hRestrictCart e he⟩
  have hPresCart : ∀ e : (Δ[1] : SSet.{v}) ⟶ B.toSSet,
      IsCartesianEdge (B.ι ≫ q) e → IsCartesianEdge q (e ≫ B.ι) := by
    intro e he
    apply hCartB.isCartesianEdge_comp_of_forall_exists hq (F := B.ι) (G := 𝟙 S) (by simp) ?_ he
    intro y b hy
    obtain ⟨a, ht, hb, ha⟩ := hLifted b y (by simpa only [Category.comp_id] using hy)
    exact ⟨a, ht, hb, hRestrictCart a ha, ha⟩
  have hAllVerts (n : ℕ) (y : Y _⦋0⦌) : y ∈ (stage n).obj (op ⦋0⦌) := by
    have h0 : y ∈ (Subcomplex.range (SSet.const y : (Δ[0] : SSet.{v}) ⟶ Y)).obj (op ⦋0⦌) :=
      ⟨stdSimplex.obj₀Equiv.symm 0, by simp⟩
    have hle : Subcomplex.range (SSet.const y : (Δ[0] : SSet.{v}) ⟶ Y) ≤ stage 0 :=
      (le_iSup (fun w : Y _⦋0⦌ ↦ Subcomplex.range (SSet.const w : (Δ[0] : SSet.{v}) ⟶ Y)) y).trans le_sup_left
    exact (hle.trans (hMono (Nat.zero_le n))) _ h0
  refine ⟨B, hBSmall, hCartB, hPresCart, fun s ↦ ?_⟩
  let Bf := fibSub B s
  let eFib : pullback (B.ι ≫ q) (SSet.const (X := (Δ[0] : SSet.{v})) s) ≅ Bf.toSSet :=
    { hom := Subcomplex.lift
        (baseChangeMap (r := B.ι) (q := q) rfl (SSet.const s))
        (by
          rintro d _ ⟨x, rfl⟩
          change ((baseChangeMap (r := B.ι) (q := q) rfl (SSet.const s) ≫ πFib s).app d x) ∈ B.obj d
          have hw : baseChangeMap (r := B.ι) (q := q) rfl (SSet.const s) ≫ πFib s =
              pullback.fst (B.ι ≫ q) (SSet.const s) ≫ B.ι := baseChangeMap_fst rfl (SSet.const s)
          rw [hw]
          exact (pullback.fst (B.ι ≫ q) (SSet.const s) |>.app d x).property)
      inv := pullback.lift
        (Subcomplex.lift (Bf.ι ≫ πFib s) (by rintro d _ ⟨x, rfl⟩; exact x.property))
        (Bf.ι ≫ pullback.snd q (SSet.const s))
        (by
          rw [Category.assoc, ← Category.assoc (Subcomplex.lift _ _), Subcomplex.lift_ι,
            Category.assoc, pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext
        · apply (cancel_mono B.ι).1
          simp only [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp]
          rw [← Category.assoc, Subcomplex.lift_ι, baseChangeMap_fst]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply (cancel_mono Bf.ι).1
        apply (cancel_mono (πFib s)).1
        simp only [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
        rw [baseChangeMap_fst, ← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι] }
  have hFactorFib : baseChangeMap (r := B.ι) (q := q) rfl (SSet.const s) = eFib.hom ≫ Bf.ι := by
    dsimp only [eFib]
    exact (Subcomplex.lift_ι _ _).symm
  let : (pullback (B.ι ≫ q) (SSet.const (X := (Δ[0] : SSet.{v})) s)).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hCartB s
  let : Bf.toSSet.Quasicategory := quasicategory_of_iso' eFib.symm
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences, hFactorFib]
  let : IsIso eFib.hom := Iso.isIso_hom eFib
  apply SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso eFib.hom)
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse Bf.ι).2
  refine ⟨⟨fun z ↦ ?_⟩, fun x y ↦ ?_⟩
  · let w : (fib s) _⦋0⦌ := HomotopyCategory.objEquiv z
    let w' : Bf.toSSet _⦋0⦌ := ⟨w, (le_iSup stage 0) _ (hAllVerts 0 ((πFib s).app (op ⦋0⦌) w))⟩
    refine ⟨HomotopyCategory.mk w', ⟨eqToIso ?_⟩⟩
    change HomotopyCategory.mk w = z
    exact HomotopyCategory.objEquiv.symm_apply_apply z
  · let Mxy := M s x.val y.val
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    let : (rightMappingSpace x.val y.val).KanComplex := rightMappingSpace_kanComplex x.val y.val
    have hLiftTo (A : Y.Subcomplex) (a b : (fibSub A s).toSSet _⦋0⦌)
        {T : SSet.{v}} (g : T ⟶ rightMappingSpace a.val b.val)
        (hg : Subcomplex.range ((rightMappingSpaceHomEquiv T a.val b.val g).val ≫ πFib s) ≤ A) :
        ∃ g' : T ⟶ rightMappingSpace a b, g' ≫ rightMappingSpaceMap (fibSub A s).ι a b = g := by
      have hsub : Subcomplex.range (rightMappingSpaceHomEquiv T a.val b.val g).val ≤ fibSub A s := by
        rintro d _ ⟨t, rfl⟩; exact hg d ⟨t, rfl⟩
      let a' : simplicialJoin T (Δ[0] : SSet.{v}) ⟶ (fibSub A s).toSSet :=
        Subcomplex.lift (rightMappingSpaceHomEquiv T a.val b.val g).val hsub
      have ha'_inl : simplicialJoinInl T Δ[0] ≫ a' = SSet.const a := by
        apply (cancel_mono (fibSub A s).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, (rightMappingSpaceHomEquiv T a.val b.val g).property.1]
        rfl
      have ha'_inr : simplicialJoinInr T Δ[0] ≫ a' = SSet.const b := by
        apply (cancel_mono (fibSub A s).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, (rightMappingSpaceHomEquiv T a.val b.val g).property.2]
        rfl
      refine ⟨(rightMappingSpaceHomEquiv T a b).symm ⟨a', ha'_inl, ha'_inr⟩, ?_⟩
      apply (rightMappingSpaceHomEquiv T ((fibSub A s).ι.app (op ⦋0⦌) a)
        ((fibSub A s).ι.app (op ⦋0⦌) b)).injective
      apply Subtype.ext
      rw [rightMappingSpaceMap_homEquiv, Equiv.apply_symm_apply]
      exact Subcomplex.lift_ι _ hsub
    have hMonoMap : Mono (rightMappingSpaceMap Bf.ι x y) := by
      constructor
      intro T g₁ g₂ h
      apply (rightMappingSpaceHomEquiv T x y).injective
      apply Subtype.ext
      apply (cancel_mono Bf.ι).1
      simpa only [rightMappingSpaceMap_homEquiv] using congrArg
        (fun j ↦ (rightMappingSpaceHomEquiv T (Bf.ι.app (op ⦋0⦌) x) (Bf.ι.app (op ⦋0⦌) y) j).val) h
    obtain ⟨incB, hincB⟩ := hLiftTo B x y Mxy.inclusion (by
      exact (le_iSup (fun z : Σ s : S _⦋0⦌, (fib s) _⦋0⦌ × (fib s) _⦋0⦌ ↦
        Subcomplex.range ((rightMappingSpaceHomEquiv _ z.2.1 z.2.2 (M z.1 z.2.1 z.2.2).inclusion).val ≫ πFib z.1))
          ⟨s, x.val, y.val⟩).trans (le_sup_right.trans (le_iSup stage 0)))
    obtain ⟨H, hH⟩ : ∃ H : rightMappingSpace x y ⊗ (Δ[1] : SSet.{v}) ⟶ rightMappingSpace x y,
        H ≫ rightMappingSpaceMap Bf.ι x y =
          rightMappingSpaceMap Bf.ι x y ▷ Δ[1] ≫ Mxy.rightHomotopy.h := by
      let qm := rightMappingSpaceMap Bf.ι x y
      refine factorAlongMono' (qm ▷ Δ[1] ≫ Mxy.rightHomotopy.h) qm ?_
      intro d
      rcases d with ⟨d⟩
      induction d using SimplexCategory.rec with
      | _ n =>
        rintro ⟨t, e⟩
        let f : (Δ[n] : SSet.{v}) ⟶ rightMappingSpace x y := SSet.yonedaEquiv.symm t
        let aCone := (rightMappingSpaceHomEquiv (Δ[n] : SSet.{v}) x y f).val
        let : (simplicialJoin (Δ[n] : SSet.{v}) Δ[0]).Finite :=
          SSet.finite_of_iso (simplicialJoinStdIso n 0).symm
        let aInB : simplicialJoin (Δ[n] : SSet.{v}) Δ[0] ⟶ B.toSSet :=
          Subcomplex.lift (aCone ≫ Bf.ι ≫ πFib s) (by
            rintro c _ ⟨u, rfl⟩
            exact (aCone.app c u).property)
        obtain ⟨k, gk, hgk⟩ := hFactor aInB
        have hgk' : gk ≫ (stage k).ι = aCone ≫ Bf.ι ≫ πFib s := by
          rw [hgk, Subcomplex.lift_ι]
        let ak : (fibSub (stage k) s).toSSet _⦋0⦌ := ⟨x.val, hAllVerts k ((πFib s).app (op ⦋0⦌) x.val)⟩
        let bk : (fibSub (stage k) s).toSSet _⦋0⦌ := ⟨y.val, hAllVerts k ((πFib s).app (op ⦋0⦌) y.val)⟩
        obtain ⟨fk, hfk⟩ := hLiftTo (stage k) ak bk (f ≫ qm) (by
          have hEq : (rightMappingSpaceHomEquiv (Δ[n] : SSet.{v}) x.val y.val (f ≫ qm)).val ≫ πFib s =
              gk ≫ (stage k).ι := by
            change (rightMappingSpaceHomEquiv (Δ[n] : SSet.{v}) (Bf.ι.app (op ⦋0⦌) x)
              (Bf.ι.app (op ⦋0⦌) y) (f ≫ rightMappingSpaceMap Bf.ι x y)).val ≫ πFib s = _
            rw [rightMappingSpaceMap_homEquiv, Category.assoc, ← hgk']
          rw [hEq]
          rintro c _ ⟨u, rfl⟩
          exact (gk.app c u).property)
        have hHomLe : homRange (stage k) s ak bk ≤ B :=
          (le_iSup (fun z : Σ s' : S _⦋0⦌, (fibSub (stage k) s').toSSet _⦋0⦌ ×
              (fibSub (stage k) s').toSSet _⦋0⦌ ↦ homRange (stage k) z.1 z.2.1 z.2.2)
            ⟨s, ak, bk⟩).trans (le_sup_right.trans (le_iSup stage (k + 1)))
        obtain ⟨L, hL⟩ := hLiftTo B x y
          (rightMappingSpaceMap (fibSub (stage k) s).ι ak bk ▷ Δ[1] ≫ Mxy.rightHomotopy.h) hHomLe
        refine ⟨L.app (op ⦋n⦌) (SSet.yonedaEquiv fk, e), ?_⟩
        have atPair := congrArg (fun j : (rightMappingSpace ak bk ⊗ (Δ[1] : SSet.{v})) ⟶
          rightMappingSpace x.val y.val ↦ j.app (op ⦋n⦌) (SSet.yonedaEquiv fk, e)) hL
        have atSimplex := congrArg SSet.yonedaEquiv hfk
        have ev : (rightMappingSpaceMap (fibSub (stage k) s).ι ak bk).app (op ⦋n⦌)
            (SSet.yonedaEquiv fk) = qm.app (op ⦋n⦌) t := by
          simp only [SSet.yonedaEquiv_comp, f, Equiv.apply_symm_apply] at atSimplex
          exact atSimplex
        exact atPair.trans (congrArg (fun u ↦ Mxy.rightHomotopy.h.app (op ⦋n⦌) (u, e)) ev)
    have hInv : HasSimplicialHomotopyInverse (rightMappingSpaceMap Bf.ι x y) := by
      let qm := rightMappingSpaceMap Bf.ι x y
      refine ⟨Mxy.retraction ≫ incB, ⟨⟨H, ?_, ?_, ?_⟩⟩, ⟨?_⟩⟩
      · apply (cancel_mono qm).1
        change (SSet.ι₀ ≫ H) ≫ qm = (qm ≫ Mxy.retraction ≫ incB) ≫ qm
        rw [Category.assoc, hH, SSet.ι₀_comp_assoc]
        calc qm ≫ SSet.ι₀ ≫ Mxy.rightHomotopy.h
            = qm ≫ Mxy.retraction ≫ Mxy.inclusion := congrArg (qm ≫ ·) Mxy.rightHomotopy.h₀
          _ = (qm ≫ Mxy.retraction ≫ incB) ≫ qm := by rw [Category.assoc, Category.assoc, hincB]
      · apply (cancel_mono qm).1
        change (SSet.ι₁ ≫ H) ≫ qm = (𝟙 _) ≫ qm
        rw [Category.assoc, hH, SSet.ι₁_comp_assoc]
        calc qm ≫ SSet.ι₁ ≫ Mxy.rightHomotopy.h
            = qm ≫ 𝟙 _ := congrArg (qm ≫ ·) Mxy.rightHomotopy.h₁
          _ = 𝟙 _ ≫ qm := by rw [Category.comp_id, Category.id_comp]
      · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
        rintro ⟨z, _⟩; exact z.property.elim
      · rw [Category.assoc, hincB]; exact Mxy.rightHomotopy
    exact (rightMappingInverse_iff_shared' Bf.ι x y).1 hInv

set_option backward.isDefEq.respectTransparency false in
/-- A strong homotopy between morphisms of naturally marked Cartesian fibrations over `S`
induces homotopic postcomposition maps on `sectionSpace · (𝟙 S)`. -/
private theorem functionSpaceIsoClass_sectionSpacePostcompose_eq_of_stronglyHomotopic
    {X Y S : SSet.{v}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    {f g : MarkedSSetOver.mk (MarkedSSet.natural p hp) p ⟶
      MarkedSSetOver.mk (MarkedSSet.natural q hq) q}
    (h : MarkedSSet.StronglyHomotopic f g) :
    functionSpaceIsoClass
        (sectionSpacePostcompose p q f.left.hom (congrArg MarkedSSet.Hom.hom (Over.w f)) (𝟙 S)) =
      functionSpaceIsoClass
        (sectionSpacePostcompose p q g.left.hom (congrArg MarkedSSet.Hom.hom (Over.w g)) (𝟙 S)) := by
  let : (sectionSpace p (𝟙 S)).Quasicategory := quasicategory_sectionSpace_of_isCartesianFibration hp
  let : (sectionSpace q (𝟙 S)).Quasicategory := quasicategory_sectionSpace_of_isCartesianFibration hq
  obtain ⟨k, hk₀, hk₁⟩ := (MarkedSSet.stronglyHomotopic_iff_coherentIso f g).1 h
  let X' := MarkedSSetOver.mk (MarkedSSet.natural p hp) p
  let Y' := MarkedSSetOver.mk (MarkedSSet.natural q hq) q
  let F := MarkedSSet.flatMapOverEquiv coherentIso.{v} X' Y' k
  let H_obj : S ⊗ (sectionSpace p (𝟙 S) ⊗ coherentIso.{v}) ⟶ Y :=
    lift
      (snd S (sectionSpace p (𝟙 S) ⊗ coherentIso.{v}) ≫ snd (sectionSpace p (𝟙 S)) coherentIso.{v})
      ((α_ S (sectionSpace p (𝟙 S)) coherentIso.{v}).inv ≫
        ((sectionSpaceHomEquiv p (𝟙 S) (sectionSpace p (𝟙 S)) (𝟙 _)).val ▷ coherentIso.{v}) ≫
        fst X coherentIso.{v}) ≫ F.1.hom
  have hH_over : H_obj ≫ q = fst S (sectionSpace p (𝟙 S) ⊗ coherentIso.{v}) ≫ 𝟙 S := by
    dsimp only [H_obj]
    rw [Category.assoc]
    have hFw : F.1.hom ≫ q = snd coherentIso.{v} X ≫ p := congrArg MarkedSSet.Hom.hom F.2
    rw [hFw, lift_snd_assoc, Category.assoc, whiskerRight_fst, ← Category.assoc]
    have hα : (α_ S (sectionSpace p (𝟙 S)) coherentIso.{v}).inv ≫
        fst (S ⊗ sectionSpace p (𝟙 S)) coherentIso.{v} =
        lift (fst S _) (snd S _ ≫ fst _ _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Category.assoc, Category.assoc, (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).property,
      ← Category.assoc (α_ S (sectionSpace p (𝟙 S)) coherentIso.{v}).inv,
      hα, lift_fst_assoc]
  let cyl : sectionSpace p (𝟙 S) ⊗ coherentIso.{v} ⟶ sectionSpace q (𝟙 S) :=
    (sectionSpaceHomEquiv q (𝟙 S) (sectionSpace p (𝟙 S) ⊗ coherentIso.{v})).symm ⟨H_obj, hH_over⟩
  refine LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder cyl ?_ ?_
  · apply (sectionSpaceHomEquiv q (𝟙 S) (sectionSpace p (𝟙 S))).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    dsimp only [cyl]
    rw [Equiv.apply_symm_apply]
    rw [← Category.id_comp (sectionSpacePostcompose p q f.left.hom _ (𝟙 S)),
      sectionSpaceHomEquiv_comp_postcompose]
    dsimp only [H_obj]
    have hF0 : (MarkedSSet.flat.map (SSet.const coherentIso.x₀) ▷ X'.left).hom ≫ F.1.hom =
        snd (Δ[0] : SSet.{v}) X ≫ f.left.hom := by
      have h1 : (MarkedSSet.flatMapOverEquiv (Δ[0] : SSet.{v}) X' Y'
          (SSet.const coherentIso.x₀ ≫ k)).1.hom =
          (MarkedSSet.flat.map (SSet.const coherentIso.x₀) ▷ X'.left).hom ≫ F.1.hom :=
        congrArg MarkedSSet.Hom.hom
          (MarkedSSet.flatMapOverEquiv_comp_parameter X' Y' (SSet.const coherentIso.x₀) k)
      rw [hk₀] at h1
      have h2 : (MarkedSSet.flatMapOverEquiv (Δ[0] : SSet.{v}) X' Y'
          (MarkedSSet.flatMapOverVertexEquiv X' Y' f)).1.hom =
          snd (Δ[0] : SSet.{v}) X ≫ f.left.hom :=
        congrArg MarkedSSet.Hom.hom (MarkedSSet.flatMapOverEquiv_vertex f)
      exact h1.symm.trans h2
    rw [← Category.assoc]
    have hLeft : (S ◁ lift (𝟙 (sectionSpace p (𝟙 S))) (SSet.const coherentIso.x₀)) ≫
        lift (snd S _ ≫ snd _ _) ((α_ S _ _).inv ≫
          ((sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val ▷ coherentIso.{v}) ≫ fst X _) =
        lift (stdSimplex.isTerminalObj₀.from _)
          ((sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val) ≫
          (MarkedSSet.flat.map (SSet.const coherentIso.x₀) ▷ X'.left).hom := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]; rfl
      · simp only [Category.assoc, lift_snd, whiskerRight_fst]
        have hId : (S ◁ lift (𝟙 (sectionSpace p (𝟙 S))) (SSet.const coherentIso.x₀) ≫
            (α_ S (sectionSpace p (𝟙 S)) coherentIso.{v}).inv) ≫
              fst (S ⊗ sectionSpace p (𝟙 S)) coherentIso.{v} = 𝟙 _ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        calc (S ◁ lift (𝟙 (sectionSpace p (𝟙 S))) (SSet.const coherentIso.x₀) ≫
                (α_ S (sectionSpace p (𝟙 S)) coherentIso.{v}).inv) ≫
                fst (S ⊗ sectionSpace p (𝟙 S)) coherentIso.{v} ≫
                  (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val
            = ((S ◁ lift (𝟙 (sectionSpace p (𝟙 S))) (SSet.const coherentIso.x₀) ≫
                (α_ S (sectionSpace p (𝟙 S)) coherentIso.{v}).inv) ≫
                fst (S ⊗ sectionSpace p (𝟙 S)) coherentIso.{v}) ≫
                  (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val := (Category.assoc _ _ _).symm
          _ = (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val := by rw [hId, Category.id_comp]
          _ = lift (stdSimplex.isTerminalObj₀.from _) (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val ≫
                (SSet.const coherentIso.x₀ ▷ X) ≫ snd coherentIso.{v} X := by
              rw [whiskerRight_snd, lift_snd]
          _ = _ := rfl
    rw [hLeft, Category.assoc, hF0, lift_snd_assoc]
  · apply (sectionSpaceHomEquiv q (𝟙 S) (sectionSpace p (𝟙 S))).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    dsimp only [cyl]
    rw [Equiv.apply_symm_apply]
    rw [← Category.id_comp (sectionSpacePostcompose p q g.left.hom _ (𝟙 S)),
      sectionSpaceHomEquiv_comp_postcompose]
    dsimp only [H_obj]
    have hF1 : (MarkedSSet.flat.map (SSet.const coherentIso.x₁) ▷ X'.left).hom ≫ F.1.hom =
        snd (Δ[0] : SSet.{v}) X ≫ g.left.hom := by
      have h1 : (MarkedSSet.flatMapOverEquiv (Δ[0] : SSet.{v}) X' Y'
          (SSet.const coherentIso.x₁ ≫ k)).1.hom =
          (MarkedSSet.flat.map (SSet.const coherentIso.x₁) ▷ X'.left).hom ≫ F.1.hom :=
        congrArg MarkedSSet.Hom.hom
          (MarkedSSet.flatMapOverEquiv_comp_parameter X' Y' (SSet.const coherentIso.x₁) k)
      rw [hk₁] at h1
      have h2 : (MarkedSSet.flatMapOverEquiv (Δ[0] : SSet.{v}) X' Y'
          (MarkedSSet.flatMapOverVertexEquiv X' Y' g)).1.hom =
          snd (Δ[0] : SSet.{v}) X ≫ g.left.hom :=
        congrArg MarkedSSet.Hom.hom (MarkedSSet.flatMapOverEquiv_vertex g)
      exact h1.symm.trans h2
    rw [← Category.assoc]
    have hRight : (S ◁ lift (𝟙 (sectionSpace p (𝟙 S))) (SSet.const coherentIso.x₁)) ≫
        lift (snd S _ ≫ snd _ _) ((α_ S _ _).inv ≫
          ((sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val ▷ coherentIso.{v}) ≫ fst X _) =
        lift (stdSimplex.isTerminalObj₀.from _)
          ((sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val) ≫
          (MarkedSSet.flat.map (SSet.const coherentIso.x₁) ▷ X'.left).hom := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]; rfl
      · simp only [Category.assoc, lift_snd, whiskerRight_fst]
        have hId : (S ◁ lift (𝟙 (sectionSpace p (𝟙 S))) (SSet.const coherentIso.x₁) ≫
            (α_ S (sectionSpace p (𝟙 S)) coherentIso.{v}).inv) ≫
              fst (S ⊗ sectionSpace p (𝟙 S)) coherentIso.{v} = 𝟙 _ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        calc (S ◁ lift (𝟙 (sectionSpace p (𝟙 S))) (SSet.const coherentIso.x₁) ≫
                (α_ S (sectionSpace p (𝟙 S)) coherentIso.{v}).inv) ≫
                fst (S ⊗ sectionSpace p (𝟙 S)) coherentIso.{v} ≫
                  (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val
            = ((S ◁ lift (𝟙 (sectionSpace p (𝟙 S))) (SSet.const coherentIso.x₁) ≫
                (α_ S (sectionSpace p (𝟙 S)) coherentIso.{v}).inv) ≫
                fst (S ⊗ sectionSpace p (𝟙 S)) coherentIso.{v}) ≫
                  (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val := (Category.assoc _ _ _).symm
          _ = (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val := by rw [hId, Category.id_comp]
          _ = lift (stdSimplex.isTerminalObj₀.from _) (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val ≫
                (SSet.const coherentIso.x₁ ▷ X) ≫ snd coherentIso.{v} X := by
              rw [whiskerRight_snd, lift_snd]
          _ = _ := rfl
    rw [hRight, Category.assoc, hF1, lift_snd_assoc]

private theorem sectionSpacePostcompose_comp {X Y Z S : SSet.{v}} {p : X ⟶ S} {q : Y ⟶ S}
    {r : Z ⟶ S} (f : X ⟶ Y) (hf : f ≫ q = p) (g : Y ⟶ Z) (hg : g ≫ r = q) :
    sectionSpacePostcompose p q f hf (𝟙 S) ≫ sectionSpacePostcompose q r g hg (𝟙 S) =
      sectionSpacePostcompose p r (f ≫ g) (by rw [Category.assoc, hg, hf]) (𝟙 S) := by
  apply (sectionSpaceHomEquiv r (𝟙 S) _).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_postcompose,
    ← Category.id_comp (sectionSpacePostcompose p q f hf (𝟙 S)),
    sectionSpaceHomEquiv_comp_postcompose, Category.assoc,
    ← Category.id_comp (sectionSpacePostcompose p r (f ≫ g) _ (𝟙 S)),
    sectionSpaceHomEquiv_comp_postcompose]

private theorem sectionSpacePostcompose_id {X S : SSet.{v}} (p : X ⟶ S) :
    sectionSpacePostcompose p p (𝟙 X) (Category.id_comp p) (𝟙 S) = 𝟙 (sectionSpace p (𝟙 S)) := by
  apply (sectionSpaceHomEquiv p (𝟙 S) _).injective
  apply Subtype.ext
  rw [← Category.id_comp (sectionSpacePostcompose p p (𝟙 X) _ (𝟙 S)),
    sectionSpaceHomEquiv_comp_postcompose, Category.comp_id]

private theorem baseChangeMap_eqToIso_sq {X Y S T : SSet.{v}} {p : X ⟶ S} {q : Y ⟶ S}
    {f : X ⟶ Y} (hf : f ≫ q = p) {g₁ g₂ : T ⟶ S} (hg : g₁ = g₂) :
    baseChangeMap (r := f) (q := q) hf g₁ ≫
        (eqToIso (congrArg (fun g : T ⟶ S ↦ pullback q g) hg)).hom =
      (eqToIso (congrArg (fun g : T ⟶ S ↦ pullback p g) hg)).hom ≫
        baseChangeMap (r := f) (q := q) hf g₂ := by
  subst hg; simp

private theorem categoricalEquivalences_sectionSpacePostcompose_of_vertexFibers
    {X Y S : SSet.{v}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : X ⟶ Y) (hf : f ≫ q = p)
    (hPres : ∀ e : (Δ[1] : SSet.{v}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f))
    (hFiber : ∀ s : S _⦋0⦌, SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f) (q := q) hf (SSet.const (X := (Δ[0] : SSet.{v})) s))) :
    SSet.categoricalEquivalences (sectionSpacePostcompose p q f hf (𝟙 S)) := by
  let : (sectionSpace p (𝟙 S)).Quasicategory := quasicategory_sectionSpace_of_isCartesianFibration hp
  let : (sectionSpace q (𝟙 S)).Quasicategory := quasicategory_sectionSpace_of_isCartesianFibration hq
  let fM : MarkedSSetOver.mk (MarkedSSet.natural p hp) p ⟶
      MarkedSSetOver.mk (MarkedSSet.natural q hq) q :=
    Over.homMk ⟨f, fun {e} he ↦ hPres e he⟩ (MarkedSSet.hom_ext hf)
  obtain ⟨rM, hLeft, hRight⟩ := MarkedSSet.exists_strongInverse_of_vertexFibers hp hq fM fun s ↦ by
    have hs : s = SSet.const (SSet.yonedaEquiv s) := by
      rw [← SSet.yonedaEquiv_symm_zero]; exact (Equiv.symm_apply_apply _ _).symm
    have hF := hFiber (SSet.yonedaEquiv s)
    let e := eqToIso (congrArg (fun g : (Δ[0] : SSet.{v}) ⟶ S ↦ pullback p g) hs)
    let e' := eqToIso (congrArg (fun g : (Δ[0] : SSet.{v}) ⟶ S ↦ pullback q g) hs)
    have hSq : baseChangeMap (r := f) (q := q) hf s ≫ e'.hom =
        e.hom ≫ baseChangeMap (r := f) (q := q) hf (SSet.const (SSet.yonedaEquiv s)) :=
      baseChangeMap_eqToIso_sq hf hs
    rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences] at hF ⊢
    exact SSet.categoricalEquivalences.of_postcomp _ e'.hom
      (SSet.categoricalEquivalences.of_isIso e'.hom)
      (hSq ▸ SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso e.hom) hF)
  refine (SSet.categoricalEquivalences_iff_exists_inverse _).2
    ⟨sectionSpacePostcompose q p rM.left.hom (congrArg MarkedSSet.Hom.hom (Over.w rM)) (𝟙 S), ?_, ?_⟩
  · have hL := functionSpaceIsoClass_sectionSpacePostcompose_eq_of_stronglyHomotopic hp hp hLeft
    have hComp : sectionSpacePostcompose p q f hf (𝟙 S) ≫
        sectionSpacePostcompose q p rM.left.hom (congrArg MarkedSSet.Hom.hom (Over.w rM)) (𝟙 S) =
        sectionSpacePostcompose p p (fM ≫ rM).left.hom
          (congrArg MarkedSSet.Hom.hom (Over.w (fM ≫ rM))) (𝟙 S) :=
      sectionSpacePostcompose_comp f hf rM.left.hom _
    rw [hComp, hL]
    exact congrArg functionSpaceIsoClass (sectionSpacePostcompose_id p)
  · have hR := functionSpaceIsoClass_sectionSpacePostcompose_eq_of_stronglyHomotopic hq hq hRight
    have hComp : sectionSpacePostcompose q p rM.left.hom (congrArg MarkedSSet.Hom.hom (Over.w rM)) (𝟙 S) ≫
        sectionSpacePostcompose p q f hf (𝟙 S) =
        sectionSpacePostcompose q q (rM ≫ fM).left.hom
          (congrArg MarkedSSet.Hom.hom (Over.w (rM ≫ fM))) (𝟙 S) :=
      sectionSpacePostcompose_comp rM.left.hom _ f hf
    rw [hComp, hR]
    exact congrArg functionSpaceIsoClass (sectionSpacePostcompose_id q)

private theorem isIso_rightMappingSpaceMap_fullSubcomplex_fiber {X S : SSet.{v}} {p : X ⟶ S}
    (V : Set (X _⦋0⦌)) (s : S _⦋0⦌)
    (a b : (pullback ((fullSubcomplexOfVertices V).ι ≫ p) (SSet.const (X := (Δ[0] : SSet.{v})) s)) _⦋0⦌) :
    IsIso (rightMappingSpaceMap
      (baseChangeMap (r := (fullSubcomplexOfVertices V).ι) (q := p) rfl
        (SSet.const (X := (Δ[0] : SSet.{v})) s)) a b) := by
  let Y := fullSubcomplexOfVertices V
  let q := Y.ι ≫ p
  let fFib := baseChangeMap (r := Y.ι) (q := p) rfl (SSet.const (X := (Δ[0] : SSet.{v})) s)
  have hMonoFib : Mono fFib := by
    constructor
    intro T g₁ g₂ h
    apply pullback.hom_ext
    · apply (cancel_mono Y.ι).1
      rw [Category.assoc, ← baseChangeMap_fst (r := Y.ι) (q := p) rfl (SSet.const s),
        Category.assoc, ← baseChangeMap_fst (r := Y.ι) (q := p) rfl (SSet.const s),
        ← Category.assoc, ← Category.assoc, h]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  apply (NatTrans.isIso_iff_isIso_app _).2; intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ hu
    apply SSet.yonedaEquiv.symm.injective
    apply (rightMappingSpaceHomEquiv _ a b).injective
    apply Subtype.ext
    apply (cancel_mono fFib).1
    have hu' : SSet.yonedaEquiv.symm u₁ ≫ rightMappingSpaceMap fFib a b =
        SSet.yonedaEquiv.symm u₂ ≫ rightMappingSpaceMap fFib a b := by
      apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hu
    simpa only [rightMappingSpaceMap_homEquiv] using
      congrArg (fun j ↦ (rightMappingSpaceHomEquiv _ (fFib.app (op ⦋0⦌) a) (fFib.app (op ⦋0⦌) b) j).val) hu'
  · intro u
    let T := SSet.stdSimplex.{v}.obj d.unop
    let cone := (rightMappingSpaceHomEquiv T
      (fFib.app (op ⦋0⦌) a) (fFib.app (op ⦋0⦌) b) (SSet.yonedaEquiv.symm u)).val
    have hRangeY : Subcomplex.range (cone ≫ pullback.fst p (SSet.const s)) ≤ Y := by
      apply simplicialJoin_range_le_fullSubcategory
      · apply range_le_fullSubcomplexOfVertices
        intro v
        have hInl := (rightMappingSpaceHomEquiv T _ _ (SSet.yonedaEquiv.symm u)).property.1
        rw [← Category.assoc, hInl]
        have hfa : (pullback.fst p (SSet.const s)).app (op ⦋0⦌) (fFib.app (op ⦋0⦌) a) =
            ((pullback.fst q (SSet.const s)).app (op ⦋0⦌) a).val :=
          ConcreteCategory.congr_hom (congr_app (baseChangeMap_fst (r := Y.ι) (q := p) rfl (SSet.const s)) (op ⦋0⦌)) a
        have hconst : (SSet.const (fFib.app (op ⦋0⦌) a) ≫ pullback.fst p (SSet.const s)).app (op ⦋0⦌) v =
            ((pullback.fst q (SSet.const s)).app (op ⦋0⦌) a).val := by
          simp [SSet.const_comp, hfa]
        rw [hconst]
        exact (mem_fullSubcomplexOfVertices_zero V _).1 ((pullback.fst q (SSet.const s)).app (op ⦋0⦌) a).property
      · apply range_le_fullSubcomplexOfVertices
        intro v
        have hInr := (rightMappingSpaceHomEquiv T _ _ (SSet.yonedaEquiv.symm u)).property.2
        rw [← Category.assoc, hInr]
        have hfb : (pullback.fst p (SSet.const s)).app (op ⦋0⦌) (fFib.app (op ⦋0⦌) b) =
            ((pullback.fst q (SSet.const s)).app (op ⦋0⦌) b).val :=
          ConcreteCategory.congr_hom (congr_app (baseChangeMap_fst (r := Y.ι) (q := p) rfl (SSet.const s)) (op ⦋0⦌)) b
        have hconst : (SSet.const (fFib.app (op ⦋0⦌) b) ≫ pullback.fst p (SSet.const s)).app (op ⦋0⦌) v =
            ((pullback.fst q (SSet.const s)).app (op ⦋0⦌) b).val := by
          simp [SSet.const_comp, hfb]
        rw [hconst]
        exact (mem_fullSubcomplexOfVertices_zero V _).1 ((pullback.fst q (SSet.const s)).app (op ⦋0⦌) b).property
    let coneY : simplicialJoin T Δ[0] ⟶ pullback q (SSet.const (X := (Δ[0] : SSet.{v})) s) :=
      pullback.lift (Subcomplex.lift (cone ≫ pullback.fst p (SSet.const s)) hRangeY)
        (cone ≫ pullback.snd p (SSet.const s))
        (by rw [Category.assoc, ← Category.assoc (Subcomplex.lift _ _), Subcomplex.lift_ι,
          Category.assoc, pullback.condition])
    have hConeY_fac : coneY ≫ fFib = cone := by
      apply pullback.hom_ext
      · rw [Category.assoc, baseChangeMap_fst, pullback.lift_fst_assoc, Subcomplex.lift_ι]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hInlY : simplicialJoinInl T Δ[0] ≫ coneY = SSet.const a := by
      apply (cancel_mono fFib).1
      rw [Category.assoc, hConeY_fac, SSet.const_comp]
      exact (rightMappingSpaceHomEquiv T _ _ (SSet.yonedaEquiv.symm u)).property.1
    have hInrY : simplicialJoinInr T Δ[0] ≫ coneY = SSet.const b := by
      apply (cancel_mono fFib).1
      rw [Category.assoc, hConeY_fac, SSet.const_comp]
      exact (rightMappingSpaceHomEquiv T _ _ (SSet.yonedaEquiv.symm u)).property.2
    let g : T ⟶ rightMappingSpace a b := (rightMappingSpaceHomEquiv T a b).symm ⟨coneY, hInlY, hInrY⟩
    refine ⟨SSet.yonedaEquiv g, ?_⟩
    rw [← SSet.yonedaEquiv_comp]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply (rightMappingSpaceHomEquiv T _ _).injective
    apply Subtype.ext
    rw [rightMappingSpaceMap_homEquiv]
    dsimp only [g]
    rw [Equiv.apply_symm_apply]
    exact hConeY_fac

private theorem isIso_rightMappingSpaceMap_fullSubcomplex_sectionSpace {X S : SSet.{v}} {p : X ⟶ S}
    (V : Set (X _⦋0⦌))
    (x y : (sectionSpace ((fullSubcomplexOfVertices V).ι ≫ p) (𝟙 S)) _⦋0⦌) :
    IsIso (rightMappingSpaceMap
      (sectionSpacePostcompose ((fullSubcomplexOfVertices V).ι ≫ p) p
        (fullSubcomplexOfVertices V).ι rfl (𝟙 S)) x y) := by
  let Y := fullSubcomplexOfVertices V
  let q := Y.ι ≫ p
  let jSec := sectionSpacePostcompose q p Y.ι rfl (𝟙 S)
  have hMonoSec : Mono jSec := by
    constructor
    intro T g₁ g₂ h
    apply (sectionSpaceHomEquiv q (𝟙 S) T).injective
    apply Subtype.ext
    apply (cancel_mono Y.ι).1
    rw [← sectionSpaceHomEquiv_comp_postcompose q p Y.ι rfl (𝟙 S) g₁,
      ← sectionSpaceHomEquiv_comp_postcompose q p Y.ι rfl (𝟙 S) g₂, h]
  apply (NatTrans.isIso_iff_isIso_app _).2; intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ hu
    apply SSet.yonedaEquiv.symm.injective
    apply (rightMappingSpaceHomEquiv _ x y).injective
    apply Subtype.ext
    apply (cancel_mono jSec).1
    have hu' : SSet.yonedaEquiv.symm u₁ ≫ rightMappingSpaceMap jSec x y =
        SSet.yonedaEquiv.symm u₂ ≫ rightMappingSpaceMap jSec x y := by
      apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hu
    simpa only [rightMappingSpaceMap_homEquiv] using
      congrArg (fun j ↦ (rightMappingSpaceHomEquiv _ (jSec.app (op ⦋0⦌) x) (jSec.app (op ⦋0⦌) y) j).val) hu'
  · intro u
    let T := SSet.stdSimplex.{v}.obj d.unop
    let cone := (rightMappingSpaceHomEquiv T
      (jSec.app (op ⦋0⦌) x) (jSec.app (op ⦋0⦌) y) (SSet.yonedaEquiv.symm u)).val
    let F := (sectionSpaceHomEquiv p (𝟙 S) (simplicialJoin T Δ[0]) cone).val
    have hRangeY : Subcomplex.range F ≤ Y := by
      apply range_le_fullSubcomplexOfVertices
      rintro ⟨s, w⟩
      have hw : (∃ t : T _⦋0⦌, (simplicialJoinInl T Δ[0]).app (op ⦋0⦌) t = w) ∨
          (∃ r : (Δ[0] : SSet.{v}) _⦋0⦌, (simplicialJoinInr T Δ[0]).app (op ⦋0⦌) r = w) :=
        simplicialJoin_vertex_mem_range T Δ[0] w
      rcases hw with ⟨t, rfl⟩ | ⟨r, rfl⟩
      · have hInl := (rightMappingSpaceHomEquiv T _ _ (SSet.yonedaEquiv.symm u)).property.1
        have hF_inl : (S ◁ simplicialJoinInl T Δ[0]) ≫ F =
            (sectionSpaceHomEquiv p (𝟙 S) T (SSet.const (jSec.app (op ⦋0⦌) x))).val := by
          rw [← hInl, ← sectionSpaceHomEquiv_comp_parameter]
        have hF_x : (sectionSpaceHomEquiv p (𝟙 S) T (SSet.const (jSec.app (op ⦋0⦌) x))).val =
            (sectionSpaceHomEquiv q (𝟙 S) T (SSet.const x)).val ≫ Y.ι := by
          rw [← sectionSpaceHomEquiv_comp_postcompose q p Y.ι rfl (𝟙 S), SSet.const_comp]
        have hEq := congr_app (hF_inl.trans hF_x) (op ⦋0⦌)
        have hPt : ((S ◁ simplicialJoinInl T Δ[0]) ≫ F).app (op ⦋0⦌) ((s, t) : (S ⊗ T) _⦋0⦌) =
            ((sectionSpaceHomEquiv q (𝟙 S) T (SSet.const x)).val ≫ Y.ι).app (op ⦋0⦌)
              ((s, t) : (S ⊗ T) _⦋0⦌) :=
          congrFun (congrArg (fun φ : (S ⊗ T) _⦋0⦌ ⟶ X _⦋0⦌ ↦ (φ : _ → _)) hEq) (s, t)
        change F.app (op ⦋0⦌) (s, (simplicialJoinInl T Δ[0]).app (op ⦋0⦌) t) ∈ V
        rw [show F.app (op ⦋0⦌) (s, (simplicialJoinInl T Δ[0]).app (op ⦋0⦌) t) =
            ((S ◁ simplicialJoinInl T Δ[0]) ≫ F).app (op ⦋0⦌) ((s, t) : (S ⊗ T) _⦋0⦌) from rfl, hPt]
        exact (mem_fullSubcomplexOfVertices_zero V _).1
          ((sectionSpaceHomEquiv q (𝟙 S) T (SSet.const x)).val.app (op ⦋0⦌) ((s, t) : (S ⊗ T) _⦋0⦌)).property
      · have hInr := (rightMappingSpaceHomEquiv T _ _ (SSet.yonedaEquiv.symm u)).property.2
        have hF_inr : (S ◁ simplicialJoinInr T Δ[0]) ≫ F =
            (sectionSpaceHomEquiv p (𝟙 S) Δ[0] (SSet.const (jSec.app (op ⦋0⦌) y))).val := by
          rw [← hInr, ← sectionSpaceHomEquiv_comp_parameter]
        have hF_y : (sectionSpaceHomEquiv p (𝟙 S) Δ[0] (SSet.const (jSec.app (op ⦋0⦌) y))).val =
            (sectionSpaceHomEquiv q (𝟙 S) Δ[0] (SSet.const y)).val ≫ Y.ι := by
          rw [← sectionSpaceHomEquiv_comp_postcompose q p Y.ι rfl (𝟙 S), SSet.const_comp]
        have hEq := congr_app (hF_inr.trans hF_y) (op ⦋0⦌)
        have hPt : ((S ◁ simplicialJoinInr T Δ[0]) ≫ F).app (op ⦋0⦌) ((s, r) : (S ⊗ Δ[0]) _⦋0⦌) =
            ((sectionSpaceHomEquiv q (𝟙 S) Δ[0] (SSet.const y)).val ≫ Y.ι).app (op ⦋0⦌)
              ((s, r) : (S ⊗ Δ[0]) _⦋0⦌) :=
          congrFun (congrArg (fun φ : (S ⊗ Δ[0]) _⦋0⦌ ⟶ X _⦋0⦌ ↦ (φ : _ → _)) hEq) (s, r)
        change F.app (op ⦋0⦌) (s, (simplicialJoinInr T Δ[0]).app (op ⦋0⦌) r) ∈ V
        rw [show F.app (op ⦋0⦌) (s, (simplicialJoinInr T Δ[0]).app (op ⦋0⦌) r) =
            ((S ◁ simplicialJoinInr T Δ[0]) ≫ F).app (op ⦋0⦌) ((s, r) : (S ⊗ Δ[0]) _⦋0⦌) from rfl, hPt]
        exact (mem_fullSubcomplexOfVertices_zero V _).1
          ((sectionSpaceHomEquiv q (𝟙 S) Δ[0] (SSet.const y)).val.app (op ⦋0⦌) ((s, r) : (S ⊗ Δ[0]) _⦋0⦌)).property
    let FY : S ⊗ simplicialJoin T Δ[0] ⟶ Y.toSSet := Subcomplex.lift F hRangeY
    let coneY : simplicialJoin T Δ[0] ⟶ sectionSpace q (𝟙 S) :=
      (sectionSpaceHomEquiv q (𝟙 S) (simplicialJoin T Δ[0])).symm ⟨FY, by
        change FY ≫ Y.ι ≫ p = fst S _ ≫ 𝟙 S
        rw [← Category.assoc, Subcomplex.lift_ι]
        exact (sectionSpaceHomEquiv p (𝟙 S) _ cone).property⟩
    have hConeY_fac : coneY ≫ jSec = cone := by
      apply (sectionSpaceHomEquiv p (𝟙 S) _).injective
      apply Subtype.ext
      rw [sectionSpaceHomEquiv_comp_postcompose]
      dsimp only [coneY]
      rw [Equiv.apply_symm_apply]
      exact Subcomplex.lift_ι F hRangeY
    have hInlY : simplicialJoinInl T Δ[0] ≫ coneY = SSet.const x := by
      apply (cancel_mono jSec).1
      rw [Category.assoc, hConeY_fac, SSet.const_comp]
      exact (rightMappingSpaceHomEquiv T _ _ (SSet.yonedaEquiv.symm u)).property.1
    have hInrY : simplicialJoinInr T Δ[0] ≫ coneY = SSet.const y := by
      apply (cancel_mono jSec).1
      rw [Category.assoc, hConeY_fac, SSet.const_comp]
      exact (rightMappingSpaceHomEquiv T _ _ (SSet.yonedaEquiv.symm u)).property.2
    let g : T ⟶ rightMappingSpace x y := (rightMappingSpaceHomEquiv T x y).symm ⟨coneY, hInlY, hInrY⟩
    refine ⟨SSet.yonedaEquiv g, ?_⟩
    rw [← SSet.yonedaEquiv_comp]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply (rightMappingSpaceHomEquiv T _ _).injective
    apply Subtype.ext
    rw [rightMappingSpaceMap_homEquiv]
    dsimp only [g]
    rw [Equiv.apply_symm_apply]
    exact hConeY_fac

/-- **Unconditional local smallness of section spaces (part of HTT Proposition 5.5.3.17(1)).**
If `p : X ⟶ S` is a Cartesian fibration over a `u`-small simplicial set `S` whose strict fibers
are locally `u`-small, then `sectionSpace p (𝟙 S)` is locally `u`-small. -/
theorem isLocallySmallQuasicategory_sectionSpace {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) [FunctorToTypes.Small.{u} S]
    (hFibLoc : ∀ s : S _⦋0⦌,
      IsLocallySmallQuasicategory.{u, v} (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s))) :
    IsLocallySmallQuasicategory.{u, v} (sectionSpace p (𝟙 S)) := by
  have hS : FunctorToTypes.Small.{u} S := inferInstance
  intro x y
  let fx : S ⟶ X := (strictSectionVertexEquiv p (𝟙 S) x).val
  let fy : S ⟶ X := (strictSectionVertexEquiv p (𝟙 S) y).val
  let V₀ : Set (X _⦋0⦌) := Set.range (fx.app (op ⦋0⦌)) ∪ Set.range (fy.app (op ⦋0⦌))
  have : Small.{u} (S _⦋0⦌) := hS (op ⦋0⦌)
  have : Small.{u} V₀ := small_union _ _
  let V : Set (X _⦋0⦌) := ⋃ n, cartesianVertexStage hp V₀ n
  have : Small.{u} V := by
    have : ∀ n : ℕ, Small.{u} (cartesianVertexStage hp V₀ n) :=
      fun n ↦ cartesianVertexStage_small hp hS n
    exact small_iUnion.{u} (cartesianVertexStage hp V₀)
  let Y := fullSubcomplexOfVertices V
  have : Small.{u} (Y.toSSet _⦋0⦌) :=
    small_of_injective (f := fun z : Y.toSSet _⦋0⦌ ↦
      (⟨z.val, (mem_fullSubcomplexOfVertices_zero V _).1 z.property⟩ : V))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : V → X _⦋0⦌) h)
  let q : Y.toSSet ⟶ S := Y.ι ≫ p
  obtain ⟨hq, _⟩ := cartesianVertexClosure_isCartesian hp V₀
  have hFibYLoc : ∀ s : S _⦋0⦌,
      IsLocallySmallQuasicategory.{u, v} (pullback q (SSet.const (X := (Δ[0] : SSet.{v})) s)) := by
    intro s a b
    let fFib := baseChangeMap (r := Y.ι) (q := p) rfl (SSet.const (X := (Δ[0] : SSet.{v})) s)
    let : IsIso (rightMappingSpaceMap fFib a b) := isIso_rightMappingSpaceMap_fullSubcomplex_fiber V s a b
    obtain ⟨K, hKs, hKk, g, hg⟩ := hFibLoc s (fFib.app (op ⦋0⦌) a) (fFib.app (op ⦋0⦌) b)
    exact ⟨K, hKs, hKk, g ≫ inv (rightMappingSpaceMap fFib a b),
      simplicialGeometricWeakEquivalences.comp_mem _ _ hg
        (simplicialGeometricWeakEquivalences.of_isIso _)⟩
  obtain ⟨B, hBSmall, hCartB, hBPres, hBFib⟩ :=
    exists_smallCartesianFiberwiseEquivalence hq hS hFibYLoc
  have hCatEq : SSet.categoricalEquivalences (sectionSpacePostcompose (B.ι ≫ q) q B.ι rfl (𝟙 S)) :=
    categoricalEquivalences_sectionSpacePostcompose_of_vertexFibers hCartB hq B.ι rfl hBPres hBFib
  let : (sectionSpace (B.ι ≫ q) (𝟙 S)).Quasicategory :=
    quasicategory_sectionSpace_of_isCartesianFibration hCartB
  let : (sectionSpace q (𝟙 S)).Quasicategory :=
    quasicategory_sectionSpace_of_isCartesianFibration hq
  let : (sectionSpace p (𝟙 S)).Quasicategory :=
    quasicategory_sectionSpace_of_isCartesianFibration hp
  have hEssY : IsEssentiallySmallQuasicategory.{u, v} (sectionSpace q (𝟙 S)) :=
    ⟨sectionSpace (B.ι ≫ q) (𝟙 S), small_sectionSpace (B.ι ≫ q) hBSmall hS, inferInstance,
      sectionSpacePostcompose (B.ι ≫ q) q B.ι rfl (𝟙 S), hCatEq⟩
  have hfxY : Subcomplex.range fx ≤ Y :=
    range_le_fullSubcomplexOfVertices V fx fun s ↦ Set.mem_iUnion.2 ⟨0, Or.inl ⟨s, rfl⟩⟩
  have hfyY : Subcomplex.range fy ≤ Y :=
    range_le_fullSubcomplexOfVertices V fy fun s ↦ Set.mem_iUnion.2 ⟨0, Or.inr ⟨s, rfl⟩⟩
  let fxY : S ⟶ Y.toSSet := Subcomplex.lift fx hfxY
  let fyY : S ⟶ Y.toSSet := Subcomplex.lift fy hfyY
  let x' : (sectionSpace q (𝟙 S)) _⦋0⦌ :=
    (strictSectionVertexEquiv q (𝟙 S)).symm ⟨fxY, by
      change fxY ≫ Y.ι ≫ p = 𝟙 S; rw [← Category.assoc, Subcomplex.lift_ι]
      exact (strictSectionVertexEquiv p (𝟙 S) x).property⟩
  let y' : (sectionSpace q (𝟙 S)) _⦋0⦌ :=
    (strictSectionVertexEquiv q (𝟙 S)).symm ⟨fyY, by
      change fyY ≫ Y.ι ≫ p = 𝟙 S; rw [← Category.assoc, Subcomplex.lift_ι]
      exact (strictSectionVertexEquiv p (𝟙 S) y).property⟩
  let jSec := sectionSpacePostcompose q p Y.ι rfl (𝟙 S)
  have hApp_jSec : ∀ z : (sectionSpace q (𝟙 S)) _⦋0⦌,
      (strictSectionVertexEquiv p (𝟙 S) (jSec.app (op ⦋0⦌) z)).val =
        (strictSectionVertexEquiv q (𝟙 S) z).val ≫ Y.ι := by
    intro z
    rw [strictSectionVertexEquiv_parameter p (𝟙 S) jSec z]
    have hz := strictSectionVertexEquiv_parameter q (𝟙 S) (𝟙 (sectionSpace q (𝟙 S))) z
    simp only [NatTrans.id_app, types_id_apply] at hz
    rw [hz, sectionSpaceParameterFamily_eq, sectionSpaceParameterFamily_eq,
      Category.assoc, Category.assoc]
    rw [← Category.id_comp jSec, sectionSpaceHomEquiv_comp_postcompose q p Y.ι rfl (𝟙 S)]
  have hx' : jSec.app (op ⦋0⦌) x' = x := by
    apply (strictSectionVertexEquiv p (𝟙 S)).injective; apply Subtype.ext
    rw [hApp_jSec x']
    dsimp only [x', fxY]
    rw [Equiv.apply_symm_apply]
    exact Subcomplex.lift_ι fx hfxY
  have hy' : jSec.app (op ⦋0⦌) y' = y := by
    apply (strictSectionVertexEquiv p (𝟙 S)).injective; apply Subtype.ext
    rw [hApp_jSec y']
    dsimp only [y', fyY]
    rw [Equiv.apply_symm_apply]
    exact Subcomplex.lift_ι fy hfyY
  let : IsIso (rightMappingSpaceMap jSec x' y') :=
    isIso_rightMappingSpaceMap_fullSubcomplex_sectionSpace V x' y'
  obtain ⟨K, hKs, hKk, g, hg⟩ := essentiallySmall_rightMappingSpace hEssY x' y'
  rw [← hx', ← hy']
  exact ⟨K, hKs, hKk, g ≫ rightMappingSpaceMap jSec x' y',
    simplicialGeometricWeakEquivalences.comp_mem _ _ hg
      (simplicialGeometricWeakEquivalences.of_isIso _)⟩

/-- Local smallness of the section space of any presentable fibration over a small base. -/
theorem IsPresentableFibration.isLocallySmallQuasicategory_sectionSpace {X S : SSet.{v}}
    {p : X ⟶ S} (hp : IsPresentableFibration.{u, v} p) [FunctorToTypes.Small.{u} S] :
    IsLocallySmallQuasicategory.{u, v} (sectionSpace p (𝟙 S)) :=
  PresentableSectionLocalization.isLocallySmallQuasicategory_sectionSpace hp.isCartesian
    fun s ↦ (hp.fiberPresentable s).1.1

/-- Any full subcategory of a locally `u`-small quasicategory is locally `u`-small. -/
theorem isLocallySmallQuasicategory_fullSubcategory {C : SSet.{v}} [C.Quasicategory]
    (hC : IsLocallySmallQuasicategory.{u, v} C) (P : ObjectProperty C.HomotopyCategory) :
    IsLocallySmallQuasicategory.{u, v} (fullSubcategory C P : SSet.{v}) := by
  intro x y
  let f := (fullSubcategory C P).ι
  have h1 : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) :=
    isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
  have hNat := rightMappingSpaceIso_naturality f x y
  have h2 : IsIso (rightMappingSpaceMap f x y ≫ (rightMappingSpaceIso _ _).hom) :=
    hNat.symm ▸ IsIso.comp_isIso
  have hIso : IsIso (rightMappingSpaceMap f x y) :=
    IsIso.of_isIso_comp_right (rightMappingSpaceMap f x y) (rightMappingSpaceIso _ _).hom
  obtain ⟨K, hKs, hKk, g, hg⟩ := hC x.val y.val
  let g' : K ⟶ rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := g
  exact ⟨K, hKs, hKk, g' ≫ inv (rightMappingSpaceMap f x y),
    simplicialGeometricWeakEquivalences.comp_mem _ _ hg
      (simplicialGeometricWeakEquivalences.of_isIso _)⟩

/-- Local smallness of the full subcategory of Cartesian sections of a presentable fibration
over a small base. -/
theorem isLocallySmallQuasicategory_cartesianSections {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, v} p) [FunctorToTypes.Small.{u} S] :
    IsLocallySmallQuasicategory.{u, v} (cartesianSections p : SSet.{v}) := by
  let : (sectionSpace p (𝟙 S)).Quasicategory := hp.quasicategory_sectionSpace
  exact isLocallySmallQuasicategory_fullSubcategory hp.isLocallySmallQuasicategory_sectionSpace _

end LocalSmallness

/-! ### Section 3: Small colimits, small limits, and base-change / edge restriction `θ_e` -/

section ColimitsLimitsAndRestriction

/-- Existence of `u`-small limits in a quasicategory `C : SSet.{v}`. -/
@[expose]
def AdmitsSmallLimits (C : SSet.{v}) : Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (d : K ⟶ C),
    ∃ q : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q

/-- Preservation of `u`-small limits by a simplicial map `f : B ⟶ C`. -/
@[expose]
def PreservesSmallLimits {B C : SSet.{v}} (f : B ⟶ C) : Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (q : simplicialLeftCone K ⟶ B),
    IsLimitDiagram q → IsLimitDiagram (q ≫ f)

/-- **Unconditional small cocompleteness of section spaces (HTT Propositions 5.1.2.2 and 5.5.3.17(1)).**
If `p : X ⟶ S` is a Cartesian fibration whose strict fibers admit `u`-small colimits, then
`sectionSpace p (𝟙 S)` admits all `u`-small colimits. -/
theorem admitsSmallColimits_sectionSpace {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌,
      PresheafAmbient.AdmitsSmallColimits.{u, v} (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s))) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} (sectionSpace p (𝟙 S)) := by
  intro K hK d
  have hFibCol (s : S _⦋0⦌) :
      ∃ c : (simplicialUndercategory (d ≫ strictFiberSectionEvaluation p s)) _⦋0⦌,
        IsInfinityColimit _ c := by
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration hp s
    obtain ⟨q, hqBase, hqCol⟩ := hfib s (d ≫ strictFiberSectionEvaluation p s)
    exact ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨q, hqBase⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hqCol)⟩
  obtain ⟨c, hcBase, hcCol, _⟩ := IsCartesianFibration.exists_colimitDiagram_sectionSpace p hp d hFibCol
  exact ⟨c, hcBase, hcCol⟩

/-- The section space of any presentable fibration admits all `u`-small colimits. -/
theorem IsPresentableFibration.admitsSmallColimits_sectionSpace {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, v} p) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} (sectionSpace p (𝟙 S)) :=
  PresentableSectionLocalization.admitsSmallColimits_sectionSpace hp.isCartesian
    fun s ↦ (hp.fiberPresentable s).2

/-- Evaluation of sections at any vertex `s` preserves all `u`-small colimits. -/
theorem preservesSmallColimits_strictFiberSectionEvaluation {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌,
      PresheafAmbient.AdmitsSmallColimits.{u, v} (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)))
    (s : S _⦋0⦌) :
    PresheafAmbient.PreservesSmallColimits.{u, v} (strictFiberSectionEvaluation p s) := by
  intro K hK q hq
  have : FunctorToTypes.Small.{u} ((𝟭 SSet).obj K) := hK
  have hFibCol (t : S _⦋0⦌) :
      ∃ v : (simplicialUndercategory
        ((simplicialRightConeDiagram.app K ≫ q) ≫ strictFiberSectionEvaluation p t)) _⦋0⦌,
        IsInfinityColimit _ v := by
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) t)).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration hp t
    obtain ⟨c, hcBase, hcCol⟩ := hfib t ((simplicialRightConeDiagram.app K ≫ q) ≫
      strictFiberSectionEvaluation p t)
    exact ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c, hcBase⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hcCol)⟩
  exact (IsCartesianFibration.isColimitDiagram_sectionSpace_iff p hp q hFibCol).1 hq s

/-- Evaluation of sections at any vertex `s` preserves all `u`-small limits for a coCartesian
fibration whose strict fibers admit `u`-small limits. -/
theorem preservesSmallLimits_strictFiberSectionEvaluation {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌,
      AdmitsSmallLimits.{u, v} (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)))
    (s : S _⦋0⦌) :
    PreservesSmallLimits.{u, v} (strictFiberSectionEvaluation p s) := by
  intro K hK q hq
  have : FunctorToTypes.Small.{u} ((𝟭 SSet).obj K) := hK
  have hFibLim (t : S _⦋0⦌) :
      ∃ v : (simplicialOvercategory
        ((simplicialLeftConeDiagram.app K ≫ q) ≫ strictFiberSectionEvaluation p t)) _⦋0⦌,
        IsInfinityLimit _ v := by
    obtain ⟨c, hcBase, hcLim⟩ := hfib t ((simplicialLeftConeDiagram.app K ≫ q) ≫
      strictFiberSectionEvaluation p t)
    exact ⟨(simplicialOvercategoryVertexEquiv _).symm ⟨c, hcBase⟩,
      (isInfinityLimit_iff_isLimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hcLim)⟩
  exact (IsCocartesianFibration.isLimitDiagram_sectionSpace_iff p hp q hFibLim).1 hq s

private def sectionSpaceIsoOfIso' {E S A B : SSet.{v}} (p : E ⟶ S) (e : A ≅ B) (b : B ⟶ S) :
    sectionSpace p b ≅ sectionSpace p (e.hom ≫ b) where
  hom := sectionSpaceRestriction e.hom p b
  inv := sectionSpaceRestrictTo p e.inv (by rw [Iso.inv_hom_id_assoc])
  hom_inv_id := by
    apply (sectionSpaceHomEquiv p b _).injective; apply Subtype.ext
    rw [sectionSpaceHomEquiv_restrictTo, ← Category.id_comp (sectionSpaceRestriction e.hom p b),
      sectionSpaceHomEquiv_comp_restriction]
    simp [← Category.assoc, ← comp_whiskerRight]
  inv_hom_id := by
    apply (sectionSpaceHomEquiv p (e.hom ≫ b) _).injective; apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction,
      ← Category.id_comp (sectionSpaceRestrictTo p e.inv _), sectionSpaceHomEquiv_restrictTo]
    simp [← Category.assoc, ← comp_whiskerRight]

private theorem op_const_eq' {S : SSet.{v}} (s : S _⦋0⦌) :
    (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const (X := (Δ[0] : SSet.{v})) s) =
      SSet.const (X := (Δ[0] : SSet.{v})) (opObjEquiv.symm s) := by
  ext n x; rfl

private def opFiberIso' {X S : SSet.{v}} (p : X ⟶ S) (s : S _⦋0⦌) :
    (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)).op ≅
      pullback (SSet.opFunctor.map p) (SSet.const (X := (Δ[0] : SSet.{v})) (opObjEquiv.symm s)) :=
  SSet.opFunctor.mapIso (pointSectionSpaceIso p (SSet.const (X := (Δ[0] : SSet.{v})) s)).symm ≪≫
    sectionSpaceOpIso p (SSet.const (X := (Δ[0] : SSet.{v})) s) ≪≫
    sectionSpaceIsoOfIso' (SSet.opFunctor.map p) (stdSimplex.opIso ⦋0⦌).symm
      (SSet.opFunctor.map (SSet.const (X := (Δ[0] : SSet.{v})) s)) ≪≫
    eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (op_const_eq' s)) ≪≫
    pointSectionSpaceIso (SSet.opFunctor.map p) (SSet.const (X := (Δ[0] : SSet.{v})) (opObjEquiv.symm s))

private theorem eqToHom_pointSectionSpaceIso' {E S : SSet.{v}} (p : E ⟶ S)
    {v₁ v₂ : (Δ[0] : SSet.{v}) ⟶ S} (h : v₁ = v₂) :
    eqToHom (congrArg (sectionSpace p) h) ≫ (pointSectionSpaceIso p v₂).hom =
      (pointSectionSpaceIso p v₁).hom ≫
        eqToHom (congrArg (fun g : (Δ[0] : SSet.{v}) ⟶ S ↦ pullback p g) h) := by
  subst h; simp

private theorem map_eqToHom_sectionSpaceOpIso' {E S B : SSet.{v}} (p : E ⟶ S)
    {b₁ b₂ : B ⟶ S} (h : b₁ = b₂) :
    SSet.opFunctor.map (eqToHom (congrArg (sectionSpace p) h)) ≫ (sectionSpaceOpIso p b₂).hom =
      (sectionSpaceOpIso p b₁).hom ≫
        eqToHom (congrArg (sectionSpace (SSet.opFunctor.map p)) (congrArg SSet.opFunctor.map h)) := by
  subst h; simp

private theorem opSecIso_eval' {X S : SSet.{v}} (p : X ⟶ S) (s : S _⦋0⦌) :
    SSet.opFunctor.map (strictFiberSectionEvaluation p s) ≫ (opFiberIso' p s).hom =
      (sectionSpaceOpIso p (𝟙 S)).hom ≫
        (eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (SSet.opFunctor.map_id S))).hom ≫
        strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s) := by
  let cs : (Δ[0] : SSet.{v}) ⟶ S := SSet.const s
  let csOp : (Δ[0] : SSet.{v}) ⟶ S.op := SSet.const (opObjEquiv.symm s)
  have h1 : strictFiberSectionEvaluation p s =
      sectionSpaceRestriction cs p (𝟙 S) ≫
        eqToHom (congrArg (sectionSpace p) (Category.comp_id cs)) ≫
        (pointSectionSpaceIso p cs).hom := by
    apply pullback.hom_ext
    · have hL := comp_strictFiberSectionEvaluation_fst p s (𝟙 (sectionSpace p (𝟙 S)))
      rw [Category.id_comp] at hL
      rw [hL, Category.assoc, Category.assoc,
        ← Category.assoc (eqToHom (congrArg (sectionSpace p) (Category.comp_id cs))),
        eqToHom_pointSectionSpaceIso' p (Category.comp_id cs),
        Category.assoc, pullback_fst_after_point_cast p (Category.comp_id cs)]
      have hR := pointSectionEvaluation_fst_eq_family p (𝟙 S) cs (𝟙 (sectionSpace p (𝟙 S)))
      rw [Category.id_comp] at hR
      exact hR.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h2 : strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s) =
      sectionSpaceRestriction csOp (SSet.opFunctor.map p) (𝟙 S.op) ≫
        eqToHom (congrArg (sectionSpace (SSet.opFunctor.map p)) (Category.comp_id csOp)) ≫
        (pointSectionSpaceIso (SSet.opFunctor.map p) csOp).hom := by
    apply pullback.hom_ext
    · have hL := comp_strictFiberSectionEvaluation_fst (SSet.opFunctor.map p) (opObjEquiv.symm s)
        (𝟙 (sectionSpace (SSet.opFunctor.map p) (𝟙 S.op)))
      rw [Category.id_comp] at hL
      rw [hL, Category.assoc, Category.assoc,
        ← Category.assoc (eqToHom (congrArg (sectionSpace (SSet.opFunctor.map p)) (Category.comp_id csOp))),
        eqToHom_pointSectionSpaceIso' (SSet.opFunctor.map p) (Category.comp_id csOp),
        Category.assoc, pullback_fst_after_point_cast (SSet.opFunctor.map p) (Category.comp_id csOp)]
      have hR := pointSectionEvaluation_fst_eq_family (SSet.opFunctor.map p) (𝟙 S.op) csOp
        (𝟙 (sectionSpace (SSet.opFunctor.map p) (𝟙 S.op)))
      rw [Category.id_comp] at hR
      exact hR.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h1, h2]
  dsimp only [opFiberIso', sectionSpaceIsoOfIso', cs, csOp]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, SSet.opFunctor.map_comp, Category.assoc]
  rw [← SSet.opFunctor.map_comp_assoc (pointSectionSpaceIso p (SSet.const s)).hom,
    Iso.hom_inv_id, SSet.opFunctor.map_id, Category.id_comp]
  rw [← Category.assoc (SSet.opFunctor.map (eqToHom _)),
    map_eqToHom_sectionSpaceOpIso' p (Category.comp_id (SSet.const s)),
    Category.assoc, ← Category.assoc (SSet.opFunctor.map (sectionSpaceRestriction _ _ _)),
    sectionSpaceOpIso_restriction, Category.assoc]
  refine congrArg ((sectionSpaceOpIso p (𝟙 S)).hom ≫ ·) ?_
  simp only [← Category.assoc]
  refine congrArg (· ≫ (pointSectionSpaceIso (SSet.opFunctor.map p)
    (SSet.const (opObjEquiv.symm s))).hom) ?_
  apply (sectionSpaceHomEquiv (SSet.opFunctor.map p) (SSet.const (opObjEquiv.symm s)) _).injective
  apply Subtype.ext
  have hcast : ∀ {E' S' B' K' : SSet.{v}} (q : E' ⟶ S') {b₁ b₂ : B' ⟶ S'} (hb : b₁ = b₂)
      (f : K' ⟶ sectionSpace q b₁),
      (sectionSpaceHomEquiv q b₂ K' (f ≫ eqToHom (congrArg (sectionSpace q) hb))).val =
        (sectionSpaceHomEquiv q b₁ K' f).val := by
    intro _ _ _ _ _ _ _ hb _; subst hb; simp
  have hcastIso : ∀ {E' S' B' K' : SSet.{v}} (q : E' ⟶ S') {b₁ b₂ : B' ⟶ S'} (hb : b₁ = b₂)
      (f : K' ⟶ sectionSpace q b₁),
      (sectionSpaceHomEquiv q b₂ K' (f ≫ (eqToIso (congrArg (sectionSpace q) hb)).hom)).val =
        (sectionSpaceHomEquiv q b₁ K' f).val := by
    intro _ _ _ _ _ _ _ hb _; subst hb; simp
  rw [hcastIso _ (op_const_eq' s), sectionSpaceHomEquiv_comp_restriction,
    hcast _ (congrArg SSet.opFunctor.map (Category.comp_id (SSet.const s))),
    ← Category.id_comp (sectionSpaceRestrictTo _ _ _), sectionSpaceHomEquiv_restrictTo]
  rw [hcast _ (Category.comp_id (SSet.const (opObjEquiv.symm s))),
    sectionSpaceHomEquiv_comp_restriction,
    ← Category.id_comp (eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (SSet.opFunctor.map_id S))).hom,
    hcastIso _ (SSet.opFunctor.map_id S)]
  rw [← Category.assoc, ← comp_whiskerRight, op_const_eq' s]

set_option backward.isDefEq.respectTransparency false in
/-- **Dual of HTT Proposition 5.1.2.2(1) for `u`-small limits.**
If `p : X ⟶ S` is a coCartesian fibration whose strict fibers admit `u`-small limits, then
`sectionSpace p (𝟙 S)` admits all `u`-small limits. -/
theorem admitsSmallLimits_sectionSpace {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌,
      AdmitsSmallLimits.{u, v} (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s))) :
    AdmitsSmallLimits.{u, v} (sectionSpace p (𝟙 S)) := by
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) :=
    (isCartesianFibration_iff_shared _).2
      ((LeanFormalizations.Quasicategories.cocartesianFibrations_iff_op_cartesianFibrations p).1
        ((isCocartesianFibration_iff_shared p).1 hp))
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : InnerFibration (SSet.opFunctor.map p) := hpOp.innerFibration
  let : (sectionSpace p (𝟙 S)).Quasicategory :=
    SSet.quasicategory_of_innerFibration
      (pullback.snd ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S)))
  let : (sectionSpace p (𝟙 S)).op.Quasicategory := quasicategory_op
  let : (sectionSpace (SSet.opFunctor.map p) (𝟙 S.op)).Quasicategory :=
    quasicategory_sectionSpace_of_isCartesianFibration hpOp
  let eSec : (sectionSpace p (𝟙 S)).op ≅ sectionSpace (SSet.opFunctor.map p) (𝟙 S.op) :=
    sectionSpaceOpIso p (𝟙 S) ≪≫
      eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (SSet.opFunctor.map_id S))
  intro K hK d
  have hOp (t : S.op _⦋0⦌) : ∃ v : (simplicialUndercategory
      ((SSet.opFunctor.map d ≫ eSec.hom) ≫
        strictFiberSectionEvaluation (SSet.opFunctor.map p) t)) _⦋0⦌,
      IsInfinityColimit _ v := by
    obtain ⟨s, rfl⟩ := opObjEquiv.symm.surjective t
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const s))
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)).op.Quasicategory := quasicategory_op
    let : (pullback (SSet.opFunctor.map p) (SSet.const (X := (Δ[0] : SSet.{v})) (opObjEquiv.symm s))).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration hpOp (opObjEquiv.symm s)
    obtain ⟨q, hqBase, hqLim⟩ := hfib s (d ≫ strictFiberSectionEvaluation p s)
    let qOp := oppositeLimitConeDiagram q ≫ (opFiberIso' p s).hom
    have hqOpCol : IsColimitDiagram qOp :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (opFiberIso' p s).hom) _).2
        ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hqLim)
    have hqOpBase : simplicialRightConeDiagram.app K.op ≫ qOp =
        (SSet.opFunctor.map d ≫ eSec.hom) ≫
          strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s) := by
      dsimp only [qOp, eSec, oppositeLimitConeDiagram]
      calc simplicialRightConeDiagram.app K.op ≫ ((simplicialLeftConeOpIso K).inv ≫
            SSet.opFunctor.map q) ≫ (opFiberIso' p s).hom
          = ((simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv) ≫
              SSet.opFunctor.map q) ≫ (opFiberIso' p s).hom := by simp only [Category.assoc]
        _ = (SSet.opFunctor.map (simplicialLeftConeDiagram.app K ≫ q)) ≫ (opFiberIso' p s).hom := by
              rw [simplicialLeftConeOpIso_inv_diagram, SSet.opFunctor.map_comp]
        _ = SSet.opFunctor.map d ≫ SSet.opFunctor.map (strictFiberSectionEvaluation p s) ≫
              (opFiberIso' p s).hom := by
              rw [hqBase, SSet.opFunctor.map_comp, Category.assoc]
        _ = _ := by rw [opSecIso_eval' p s]; simp only [Iso.trans_hom, Category.assoc]
    exact ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨qOp, hqOpBase⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hqOpCol)⟩
  obtain ⟨cOp, hcOpBase, hcOpCol, _⟩ :=
    IsCartesianFibration.exists_colimitDiagram_sectionSpace (SSet.opFunctor.map p) hpOp
      (SSet.opFunctor.map d ≫ eSec.hom) hOp
  let c : simplicialLeftCone K ⟶ sectionSpace p (𝟙 S) :=
    SSet.opEquivalence.fullyFaithfulFunctor.preimage
      ((simplicialLeftConeOpIso K).hom ≫ cOp ≫ eSec.inv)
  have hcOp_eq : oppositeLimitConeDiagram c = cOp ≫ eSec.inv := by
    unfold oppositeLimitConeDiagram
    change (simplicialLeftConeOpIso K).inv ≫
        SSet.opEquivalence.functor.map (SSet.opEquivalence.fullyFaithfulFunctor.preimage _) = _
    rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage, Iso.inv_hom_id_assoc]
  refine ⟨c, ?_, ?_⟩
  · apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    change SSet.opFunctor.map (simplicialLeftConeDiagram.app K ≫ c) = SSet.opFunctor.map d
    rw [SSet.opFunctor.map_comp, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc]
    change simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c = SSet.opFunctor.map d
    rw [hcOp_eq, ← Category.assoc, hcOpBase, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · apply (isLimitDiagram_iff_isColimitDiagram_opposite c).2
    rw [hcOp_eq]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eSec.inv) cOp).2 hcOpCol

/-- Base-change restriction functor on section spaces along any simplicial map `i : S' ⟶ S`:
`sectionSpaceBaseChange p i : sectionSpace p (𝟙 S) ⟶ sectionSpace (pullback.snd p i) (𝟙 S')`.
For an edge `e : Δ[1] ⟶ S`, this is Lurie's functor `θ_e : 𝒞 ⟶ Map_S(Δ¹, X)` in the proof of
HTT Proposition 5.5.3.17. -/
@[expose]
def sectionSpaceBaseChange {X S S' : SSet.{v}} (p : X ⟶ S) (i : S' ⟶ S) :
    sectionSpace p (𝟙 S) ⟶ sectionSpace (pullback.snd p i) (𝟙 S') :=
  let C := sectionSpace p (𝟙 S)
  let F : S' ⊗ C ⟶ X := (i ▷ C) ≫ (sectionSpaceHomEquiv p (𝟙 S) C (𝟙 C)).val
  let F' : S' ⊗ C ⟶ pullback p i :=
    pullback.lift F (fst S' C) (by
      dsimp only [F]
      rw [Category.assoc, (sectionSpaceHomEquiv p (𝟙 S) C (𝟙 C)).property,
        whiskerRight_fst_assoc, Category.comp_id])
  (sectionSpaceHomEquiv (pullback.snd p i) (𝟙 S') C).symm ⟨F', by
    rw [pullback.lift_snd, Category.comp_id]⟩

/-- Strict isomorphism identifying sections of the pulled-back fibration `pullback.snd p i` with
`sectionSpace p i` (`Map_S(S', X)`). -/
@[expose]
def sectionSpacePullbackIso {X S S' : SSet.{v}} (p : X ⟶ S) (i : S' ⟶ S) :
    sectionSpace (pullback.snd p i) (𝟙 S') ≅ sectionSpace p i where
  hom :=
    let C' := sectionSpace (pullback.snd p i) (𝟙 S')
    (sectionSpaceHomEquiv p i C').symm
      ⟨(sectionSpaceHomEquiv (pullback.snd p i) (𝟙 S') C' (𝟙 C')).val ≫ pullback.fst p i, by
        rw [Category.assoc, pullback.condition, ← Category.assoc,
          (sectionSpaceHomEquiv (pullback.snd p i) (𝟙 S') C' (𝟙 C')).property, Category.comp_id]⟩
  inv :=
    let D := sectionSpace p i
    let F := (sectionSpaceHomEquiv p i D (𝟙 D)).val
    (sectionSpaceHomEquiv (pullback.snd p i) (𝟙 S') D).symm
      ⟨pullback.lift F (fst S' D) (by
        rw [(sectionSpaceHomEquiv p i D (𝟙 D)).property]), by
        rw [pullback.lift_snd, Category.comp_id]⟩
  hom_inv_id := by
    apply (sectionSpaceHomEquiv (pullback.snd p i) (𝟙 S')
      (sectionSpace (pullback.snd p i) (𝟙 S'))).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    dsimp only
    rw [Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← sectionSpaceHomEquiv_comp_parameter,
        Category.comp_id, Equiv.apply_symm_apply]
    · rw [Category.assoc, pullback.lift_snd, whiskerLeft_fst,
        (sectionSpaceHomEquiv (pullback.snd p i) (𝟙 S') _ (𝟙 _)).property, Category.comp_id]
  inv_hom_id := by
    apply (sectionSpaceHomEquiv p i (sectionSpace p i)).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter]
    dsimp only
    rw [Equiv.apply_symm_apply, ← Category.assoc, ← sectionSpaceHomEquiv_comp_parameter]
    simp only [Category.comp_id, Equiv.apply_symm_apply, pullback.lift_fst]

/-- Under `sectionSpacePullbackIso p i`, `sectionSpaceBaseChange p i` is literally
`sectionSpaceRestriction i p (𝟙 S)` (up to `i ≫ 𝟙 S = i`). -/
theorem sectionSpaceBaseChange_comp_pullbackIso {X S S' : SSet.{v}} (p : X ⟶ S) (i : S' ⟶ S) :
    sectionSpaceBaseChange p i ≫ (sectionSpacePullbackIso p i).hom =
      sectionSpaceRestriction i p (𝟙 S) ≫ eqToHom (congrArg (sectionSpace p) (Category.comp_id i)) := by
  apply (sectionSpaceHomEquiv p i _).injective
  apply Subtype.ext
  have hcast : ∀ {b₁ b₂ : S' ⟶ S} (hb : b₁ = b₂) (f : sectionSpace p (𝟙 S) ⟶ sectionSpace p b₁),
      (sectionSpaceHomEquiv p b₂ _ (f ≫ eqToHom (congrArg (sectionSpace p) hb))).val =
        (sectionSpaceHomEquiv p b₁ _ f).val := by
    intro _ _ hb _; subst hb; simp
  rw [hcast (Category.comp_id i), ← Category.id_comp (sectionSpaceRestriction i p (𝟙 S)),
    sectionSpaceHomEquiv_comp_restriction]
  rw [sectionSpaceHomEquiv_comp_parameter]
  dsimp only [sectionSpacePullbackIso]
  rw [Equiv.apply_symm_apply, ← Category.assoc, ← sectionSpaceHomEquiv_comp_parameter]
  dsimp only [sectionSpaceBaseChange]
  simp only [Category.comp_id, Equiv.apply_symm_apply, pullback.lift_fst]

/-- `sectionSpaceBaseChange p i` strictly intertwines strict-fiber evaluation with
`strictFiberPullbackIso p i s'`. -/
@[reassoc]
theorem sectionSpaceBaseChange_eval {X S S' : SSet.{v}} (p : X ⟶ S) (i : S' ⟶ S) (s' : S' _⦋0⦌) :
    sectionSpaceBaseChange p i ≫
        strictFiberSectionEvaluation (pullback.snd p i) s' ≫ (strictFiberPullbackIso p i s').hom =
      strictFiberSectionEvaluation p (i.app (op ⦋0⦌) s') := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, strictFiberPullbackIso_hom_fst,
      ← Category.assoc (strictFiberSectionEvaluation (pullback.snd p i) s'),
      ← Category.assoc (sectionSpaceBaseChange p i),
      comp_strictFiberSectionEvaluation_fst (pullback.snd p i) s' (sectionSpaceBaseChange p i),
      Category.assoc]
    dsimp only [sectionSpaceBaseChange]
    rw [Equiv.apply_symm_apply, pullback.lift_fst, ← Category.assoc]
    have hLift : lift (SSet.const s') (𝟙 (sectionSpace p (𝟙 S))) ≫ (i ▷ sectionSpace p (𝟙 S)) =
        lift (SSet.const (i.app (op ⦋0⦌) s')) (𝟙 (sectionSpace p (𝟙 S))) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
      · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
    rw [hLift]
    have hR := comp_strictFiberSectionEvaluation_fst p (i.app (op ⦋0⦌) s') (𝟙 (sectionSpace p (𝟙 S)))
    rw [Category.id_comp] at hR
    exact hR.symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The edge restriction functor `θ_e : sectionSpace p (𝟙 S) ⟶ sectionSpace (pullback.snd p e) (𝟙 Δ[1])`
associated to an edge `e : Δ[1] ⟶ S`, as in the proof of HTT Proposition 5.5.3.17. -/
@[expose]
def edgeRestriction {X S : SSet.{v}} (p : X ⟶ S) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    sectionSpace p (𝟙 S) ⟶ sectionSpace (pullback.snd p e) (𝟙 Δ[1]) :=
  sectionSpaceBaseChange p e

set_option backward.isDefEq.respectTransparency false in
/-- `sectionSpaceBaseChange p i` preserves all `u`-small colimits whenever `p` is a Cartesian
fibration whose strict fibers admit `u`-small colimits. -/
theorem preservesSmallColimits_sectionSpaceBaseChange {X S S' : SSet.{v}} {p : X ⟶ S}
    (hp : IsCartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌,
      PresheafAmbient.AdmitsSmallColimits.{u, v} (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)))
    (i : S' ⟶ S) :
    PresheafAmbient.PreservesSmallColimits.{u, v} (sectionSpaceBaseChange p i) := by
  let p' := pullback.snd p i
  have hp' : IsCartesianFibration p' :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p i) hp
  intro K hK q hq
  have : FunctorToTypes.Small.{u} ((𝟭 SSet).obj K) := hK
  have hFibCol' (s' : S' _⦋0⦌) :
      ∃ v : (simplicialUndercategory
        ((simplicialRightConeDiagram.app K ≫ (q ≫ sectionSpaceBaseChange p i)) ≫
          strictFiberSectionEvaluation p' s')) _⦋0⦌,
        IsInfinityColimit _ v := by
    let : (pullback p' (SSet.const (X := (Δ[0] : SSet.{v})) s')).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration hp' s'
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) (i.app (op ⦋0⦌) s'))).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration hp (i.app (op ⦋0⦌) s')
    have hAdmits' : PresheafAmbient.AdmitsSmallColimits.{u, v}
        (pullback p' (SSet.const (X := (Δ[0] : SSet.{v})) s')) :=
      admitsSmallColimits_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso (strictFiberPullbackIso p i s').inv)
        (hfib (i.app (op ⦋0⦌) s'))
    obtain ⟨c, hcBase, hcCol⟩ := hAdmits'
      ((simplicialRightConeDiagram.app K ≫ (q ≫ sectionSpaceBaseChange p i)) ≫
        strictFiberSectionEvaluation p' s')
    exact ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c, hcBase⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hcCol)⟩
  refine (IsCartesianFibration.isColimitDiagram_sectionSpace_iff p' hp' (q ≫ sectionSpaceBaseChange p i)
    hFibCol').2 fun s' ↦ ?_
  let : (pullback p' (SSet.const (X := (Δ[0] : SSet.{v})) s')).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hp' s'
  let : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) (i.app (op ⦋0⦌) s'))).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hp (i.app (op ⦋0⦌) s')
  apply (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (strictFiberPullbackIso p i s').hom) _).1
  rw [Category.assoc, Category.assoc, sectionSpaceBaseChange_eval]
  exact preservesSmallColimits_strictFiberSectionEvaluation hp hfib (i.app (op ⦋0⦌) s') q hq

/-- For any presentable fibration `p : X ⟶ S` and any edge `e : Δ[1] ⟶ S`, the edge restriction
functor `θ_e = edgeRestriction p e` preserves all `u`-small colimits (HTT Proposition 5.1.2.2). -/
theorem preservesSmallColimits_edgeRestriction {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, v} p) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    PresheafAmbient.PreservesSmallColimits.{u, v} (edgeRestriction p e) :=
  preservesSmallColimits_sectionSpaceBaseChange hp.isCartesian (fun s ↦ (hp.fiberPresentable s).2) e

set_option backward.isDefEq.respectTransparency false in
/-- `sectionSpaceBaseChange p i` preserves any limit diagram whose strict-fiber base diagrams admit
limits (HTT Proposition 5.1.2.2, dual form). -/
theorem preservesLimitDiagram_sectionSpaceBaseChange {K X S S' : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (i : S' ⟶ S)
    (q : simplicialLeftCone K ⟶ sectionSpace p (𝟙 S))
    (hfib : ∀ s : S _⦋0⦌, ∃ v : (simplicialOvercategory
      ((simplicialLeftConeDiagram.app K ≫ q) ≫ strictFiberSectionEvaluation p s)) _⦋0⦌,
      IsInfinityLimit _ v)
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ sectionSpaceBaseChange p i) := by
  let p' := pullback.snd p i
  have hp' : IsCocartesianFibration p' :=
    isCocartesianFibration_of_isPullback' (IsPullback.of_hasPullback p i) hp
  have hFibLim' (s' : S' _⦋0⦌) :
      ∃ v : (simplicialOvercategory
        ((simplicialLeftConeDiagram.app K ≫ (q ≫ sectionSpaceBaseChange p i)) ≫
          strictFiberSectionEvaluation p' s')) _⦋0⦌,
        IsInfinityLimit _ v := by
    let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
    let : InnerFibration p' := ((isCocartesianFibration_iff_exists_isCocartesianEdge p').1 hp').1
    let : (pullback p' (SSet.const (X := (Δ[0] : SSet.{v})) s')).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd p' (SSet.const s'))
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) (i.app (op ⦋0⦌) s'))).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const _))
    obtain ⟨v, hv⟩ := hfib (i.app (op ⦋0⦌) s')
    let c : simplicialLeftCone K ⟶ pullback p (SSet.const (i.app (op ⦋0⦌) s')) :=
      (simplicialOvercategoryVertexEquiv _ v).val
    have hcBase : simplicialLeftConeDiagram.app K ≫ c =
        (simplicialLeftConeDiagram.app K ≫ q) ≫ strictFiberSectionEvaluation p (i.app (op ⦋0⦌) s') :=
      (simplicialOvercategoryVertexEquiv _ v).property
    have hcLim : IsLimitDiagram c := (isInfinityLimit_iff_isLimitDiagram _ v).1 hv
    let c' := c ≫ (strictFiberPullbackIso p i s').inv
    have hc'Base : simplicialLeftConeDiagram.app K ≫ c' =
        (simplicialLeftConeDiagram.app K ≫ (q ≫ sectionSpaceBaseChange p i)) ≫
          strictFiberSectionEvaluation p' s' := by
      dsimp only [c']
      rw [← Category.assoc, hcBase]
      apply (cancel_mono (strictFiberPullbackIso p i s').hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      dsimp only [p']
      simp only [Category.assoc, sectionSpaceBaseChange_eval]
    have hc'Lim : IsLimitDiagram c' :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso (strictFiberPullbackIso p i s').inv) c).2 hcLim
    exact ⟨(simplicialOvercategoryVertexEquiv _).symm ⟨c', hc'Base⟩,
      (isInfinityLimit_iff_isLimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hc'Lim)⟩
  refine (IsCocartesianFibration.isLimitDiagram_sectionSpace_iff p' hp' (q ≫ sectionSpaceBaseChange p i)
    hFibLim').2 fun s' ↦ ?_
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : InnerFibration p' := ((isCocartesianFibration_iff_exists_isCocartesianEdge p').1 hp').1
  let : (pullback p' (SSet.const (X := (Δ[0] : SSet.{v})) s')).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p' (SSet.const s'))
  let : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) (i.app (op ⦋0⦌) s'))).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const _))
  apply (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso (strictFiberPullbackIso p i s').hom) _).1
  rw [Category.assoc, Category.assoc, sectionSpaceBaseChange_eval]
  exact (IsCocartesianFibration.isLimitDiagram_sectionSpace_iff p hp q hfib).1 hq (i.app (op ⦋0⦌) s')

/-- For any coCartesian fibration `p : X ⟶ S` whose strict fibers admit `u`-small limits and any
edge `e : Δ[1] ⟶ S`, `θ_e = edgeRestriction p e` preserves all `u`-small limits. -/
theorem preservesSmallLimits_edgeRestriction {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌,
      AdmitsSmallLimits.{u, v} (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) s)))
    (e : (Δ[1] : SSet.{v}) ⟶ S) :
    PreservesSmallLimits.{u, v} (edgeRestriction p e) := by
  intro K hK q hq
  have : FunctorToTypes.Small.{u} ((𝟭 SSet).obj K) := hK
  refine preservesLimitDiagram_sectionSpaceBaseChange hp e q (fun s ↦ ?_) hq
  obtain ⟨c, hcBase, hcLim⟩ := hfib s ((simplicialLeftConeDiagram.app K ≫ q) ≫
    strictFiberSectionEvaluation p s)
  exact ⟨(simplicialOvercategoryVertexEquiv _).symm ⟨c, hcBase⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hcLim)⟩

end ColimitsLimitsAndRestriction

/-! ### Section 4: Edgewise Cartesian-section subcategories `𝒞(e)` and `𝒞₀ = ⋂_e 𝒞(e)` -/

section EdgeIntersection

variable {X S : SSet.{v}} (p : X ⟶ S)

/-- For an edge `e : Δ[1] ⟶ S`, the object property on `sectionSpace p (𝟙 S)` selecting those
sections that carry `e` to a `p`-Cartesian edge of `X` (`𝒞(e)` in HTT Proposition 5.5.3.17). -/
@[expose]
def edgeCartesianProperty (e : (Δ[1] : SSet.{v}) ⟶ S) :
    ObjectProperty (sectionSpace p (𝟙 S)).HomotopyCategory :=
  fun x ↦ IsCartesianEdge p (e ≫ (strictSectionVertexEquiv p (𝟙 S) (HomotopyCategory.objEquiv x)).val)

/-- The full subcategory `𝒞(e) ⊆ sectionSpace p (𝟙 S)` spanned by sections carrying `e` to a
`p`-Cartesian edge of `X`. -/
abbrev edgeCartesianSections (e : (Δ[1] : SSet.{v}) ⟶ S) : (sectionSpace p (𝟙 S)).Subcomplex :=
  fullSubcategory (sectionSpace p (𝟙 S)) (edgeCartesianProperty p e)

private theorem edgeRestriction_vertex_fst (e : (Δ[1] : SSet.{v}) ⟶ S)
    (x : (sectionSpace p (𝟙 S)) _⦋0⦌) :
    (strictSectionVertexEquiv (pullback.snd p e) (𝟙 Δ[1])
        ((edgeRestriction p e).app (op ⦋0⦌) x)).val ≫ pullback.fst p e =
      e ≫ (strictSectionVertexEquiv p (𝟙 S) x).val := by
  rw [strictSectionVertexEquiv_parameter (pullback.snd p e) (𝟙 Δ[1]) (edgeRestriction p e) x]
  rw [sectionSpaceParameterFamily_eq]
  dsimp only [edgeRestriction, sectionSpaceBaseChange]
  rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, pullback.lift_fst]
  have hx := strictSectionVertexEquiv_parameter p (𝟙 S) (𝟙 (sectionSpace p (𝟙 S))) x
  simp only [NatTrans.id_app, types_id_apply] at hx
  rw [sectionSpaceParameterFamily_eq] at hx
  rw [hx, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Over the walking arrow `Δ[1]`, `cartesianSectionsProperty p` coincides literally with
`cartesianSectionProperty p` (from `ReflectiveCartesianSections`), since every degenerate edge
of `Δ[1]` is carried to a degenerate, hence `p`-Cartesian, edge. -/
theorem cartesianSectionsProperty_eq_cartesianSectionProperty {M : SSet.{v}} (q : M ⟶ Δ[1])
    (hq : IsCartesianFibration q) :
    cartesianSectionsProperty q = cartesianSectionProperty q := by
  ext x
  constructor
  · intro hx
    simpa only [cartesianSectionProperty, Category.id_comp] using hx (𝟙 Δ[1])
  · intro hx e
    let d := stdSimplex.fullyFaithful.preimage e
    have hd : stdSimplex.map d = e := stdSimplex.fullyFaithful.map_preimage e
    have hFin : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    have hm : d.toOrderHom 0 ≤ d.toOrderHom 1 := d.toOrderHom.monotone (by decide)
    have hext (g : ⦋1⦌ ⟶ ⦋1⦌) (h0 : d.toOrderHom 0 = g.toOrderHom 0)
        (h1 : d.toOrderHom 1 = g.toOrderHom 1) : d = g := by
      apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext i; fin_cases i
      · exact h0
      · exact h1
    have hconst (i : Fin 2) (h : d = SimplexCategory.const ⦋1⦌ ⦋1⦌ i) :
        e = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      rw [← hd, h]
      apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro a
      apply stdSimplex.ext; intro j; rfl
    rcases hFin (d.toOrderHom 0) with h0 | h0 <;> rcases hFin (d.toOrderHom 1) with h1 | h1
    · rw [hconst 0 (hext _ h0 h1), SSet.const_comp]
      exact hq.isCartesianEdge_const _
    · have hid : e = 𝟙 Δ[1] := by
        have h : d = 𝟙 ⦋1⦌ := hext _ h0 h1
        rw [← hd, h, CategoryTheory.Functor.map_id]
      rw [hid, Category.id_comp]
      exact hx
    · rw [h0, h1] at hm
      exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hm)
    · rw [hconst 1 (hext _ h0 h1), SSet.const_comp]
      exact hq.isCartesianEdge_const _

/-- For a Cartesian fibration `p : X ⟶ S` and an edge `e : Δ[1] ⟶ S`, a section `x` belongs to
`𝒞(e)` if and only if `θ_e(x)` is a Cartesian section over `Δ[1]`. -/
theorem edgeCartesianProperty_iff_edgeRestriction (hp : IsCartesianFibration p)
    (e : (Δ[1] : SSet.{v}) ⟶ S) (x : (sectionSpace p (𝟙 S)).HomotopyCategory) :
    edgeCartesianProperty p e x ↔
      cartesianSectionProperty (pullback.snd p e)
        ((mapHomotopyCategory (edgeRestriction p e)).obj x) := by
  obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  change IsCartesianEdge p (e ≫ (strictSectionVertexEquiv p (𝟙 S) v).val) ↔
    IsCartesianEdge (pullback.snd p e)
      (strictSectionVertexEquiv (pullback.snd p e) (𝟙 Δ[1])
        ((edgeRestriction p e).app (op ⦋0⦌) v)).val
  rw [hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e),
    edgeRestriction_vertex_fst p e v]

/-- Equivalent form using `cartesianSectionsProperty (pullback.snd p e)`. -/
theorem edgeCartesianProperty_iff_cartesianSectionsProperty_edgeRestriction
    (hp : IsCartesianFibration p) (e : (Δ[1] : SSet.{v}) ⟶ S)
    (x : (sectionSpace p (𝟙 S)).HomotopyCategory) :
    edgeCartesianProperty p e x ↔
      cartesianSectionsProperty (pullback.snd p e)
        ((mapHomotopyCategory (edgeRestriction p e)).obj x) := by
  have hpe : IsCartesianFibration (pullback.snd p e) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp
  rw [cartesianSectionsProperty_eq_cartesianSectionProperty _ hpe]
  exact edgeCartesianProperty_iff_edgeRestriction p hp e x

/-- Exact subcomplex preimage identification `𝒞(e) = θ_e⁻¹(Map_S⁰(Δ¹, X))`. -/
theorem edgeCartesianSections_eq_preimage (hp : IsCartesianFibration p)
    (e : (Δ[1] : SSet.{v}) ⟶ S) :
    edgeCartesianSections p e =
      (cartesianSections (pullback.snd p e)).preimage (edgeRestriction p e) := by
  ext d x
  change (∀ v : ⦋0⦌ ⟶ d.unop, edgeCartesianProperty p e
      (HomotopyCategory.mk ((sectionSpace p (𝟙 S)).map v.op x))) ↔
    (∀ v : ⦋0⦌ ⟶ d.unop, cartesianSectionsProperty (pullback.snd p e)
      (HomotopyCategory.mk ((sectionSpace (pullback.snd p e) (𝟙 Δ[1])).map v.op
        ((edgeRestriction p e).app d x))))
  refine forall_congr' fun v ↦ ?_
  rw [← NatTrans.naturality_apply]
  exact edgeCartesianProperty_iff_cartesianSectionsProperty_edgeRestriction p hp e _

/-- Object-property intersection identity `𝒞₀ = ⋂_e 𝒞(e)`. -/
theorem cartesianSectionsProperty_iff_forall_edge (x : (sectionSpace p (𝟙 S)).HomotopyCategory) :
    cartesianSectionsProperty p x ↔
      ∀ e : (Δ[1] : SSet.{v}) ⟶ S, edgeCartesianProperty p e x :=
  Iff.rfl

/-- Exact subcomplex intersection identity `𝒞₀ = ⋂_e 𝒞(e)`. -/
theorem cartesianSections_eq_iInf_edgeCartesianSections :
    cartesianSections p = ⨅ e : (Δ[1] : SSet.{v}) ⟶ S, edgeCartesianSections p e := by
  ext d x
  simp only [Subfunctor.iInf_obj, Set.mem_iInter, mem_fullSubcategory_obj,
    cartesianSectionsProperty, edgeCartesianProperty]
  exact forall_comm

/-- When `S` is `u`-small, the indexing collection of all edges `e : Δ[1] ⟶ S` is `u`-small. -/
theorem small_edges_of_small {S : SSet.{v}} [FunctorToTypes.Small.{u} S] :
    Small.{u} ((Δ[1] : SSet.{v}) ⟶ S) := by
  have : Small.{u} (S _⦋1⦌) := (inferInstance : FunctorToTypes.Small.{u} S) (op ⦋1⦌)
  exact small_of_injective SSet.yonedaEquiv.injective

private theorem homMk_surjective' {C : SSet.{v}} [C.Quasicategory]
    {x y : C _⦋0⦌} (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : C.Edge x y, HomotopyCategory.homMk e = g := by
  suffices h : ∀ {a b : C.HomotopyCategory} (m : a ⟶ b),
      ∃ e : C.Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        HomotopyCategory.homMk e = m from h g
  intro a b m
  induction m using SSet.HomotopyCategory.hom_rec with
  | homMk e => exact ⟨e, rfl⟩
  | comp m₁ m₂ hm₁ hm₂ =>
    obtain ⟨e₁, rfl⟩ := hm₁
    obtain ⟨e₂, rfl⟩ := hm₂
    obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
    exact ⟨Edge.ofTruncated p,
      (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.ofTruncated hp)).symm⟩

/-- Over `Δ[1]`, the property `cartesianSectionProperty` is closed under isomorphism in the
homotopy category of `sectionSpace q (𝟙 Δ[1])`. -/
theorem isClosedUnderIsomorphisms_cartesianSectionProperty {M : SSet.{v}} (q : M ⟶ Δ[1])
    (hq : IsCartesianFibration q) :
    (cartesianSectionProperty q).IsClosedUnderIsomorphisms := by
  let : InnerFibration q := hq.innerFibration
  let : M.Quasicategory := quasicategory_of_innerFibration q
  let : (sectionSpace q (𝟙 Δ[1])).Quasicategory :=
    quasicategory_sectionSpace_of_isCartesianFibration hq
  refine ⟨fun {a b} i ha ↦ ?_⟩
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective b
  obtain ⟨eEdge, heEdge⟩ := homMk_surjective' i.hom
  let α : (Δ[1] : SSet.{v}) ⟶ sectionSpace q (𝟙 Δ[1]) := SSet.yonedaEquiv.symm eEdge.edge
  have hαIso : IsIso (HomotopyCategory.homMk eEdge) := heEdge ▸ inferInstance
  let square : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ M :=
    (sectionSpaceHomEquiv q (𝟙 Δ[1]) Δ[1] α).val
  have hSquare_over : square ≫ q = fst Δ[1] Δ[1] := by
    simpa only [Category.comp_id] using (sectionSpaceHomEquiv q (𝟙 Δ[1]) Δ[1] α).property
  have hSquare_horiz (j : Fin 2) :
      (Δ[1] ◁ (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{v}) ⟶ Δ[1])) ≫ square =
        fst Δ[1] Δ[0] ≫ (strictSectionVertexEquiv q (𝟙 Δ[1])
          (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))).val := by
    have h1 := strictSectionVertexEquiv_parameter q (𝟙 Δ[1]) α (stdSimplex.obj₀Equiv.symm j)
    rw [sectionSpaceParameterFamily_eq] at h1
    rw [h1, ← Category.assoc, ← Category.assoc]
    congr 1
  have hHoriz0 : SSet.ι₀ ≫ square = (strictSectionVertexEquiv q (𝟙 Δ[1]) x).val := by
    have hα0 : α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
      have h := eEdge.δ_one_yonedaEquiv_symm
      have hc := congrArg SSet.yonedaEquiv h
      simpa only [α, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply] using hc
    have h0 : SSet.ι₀ = lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (Δ[1] ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [h0, Category.assoc, hSquare_horiz 0, ← Category.assoc, lift_fst, Category.id_comp, hα0]
  have hHoriz1 : SSet.ι₁ ≫ square = (strictSectionVertexEquiv q (𝟙 Δ[1]) y).val := by
    have hα1 : α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
      have h := eEdge.δ_zero_yonedaEquiv_symm
      have hc := congrArg SSet.yonedaEquiv h
      simpa only [α, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply] using hc
    have h1 : SSet.ι₁ = lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (Δ[1] ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{v}) ⟶ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [h1, Category.assoc, hSquare_horiz 1, ← Category.assoc, lift_fst, Category.id_comp, hα1]
  have hVert (j : Fin 2) :
      IsCartesianEdge q (leftCylinderEndpoint j Δ[1] ≫ square) := by
    let evM : sectionSpace q (𝟙 Δ[1]) ⟶ M :=
      strictFiberSectionEvaluation q (stdSimplex.obj₀Equiv.symm j) ≫
        pullback.fst q (SSet.const (stdSimplex.obj₀Equiv.symm j))
    have hEvEq : leftCylinderEndpoint j Δ[1] ≫ square = α ≫ evM := by
      dsimp only [evM, square]
      rw [comp_strictFiberSectionEvaluation_fst q (stdSimplex.obj₀Equiv.symm j) α]
      rfl
    rw [hEvEq]
    have hIsoMap : IsIso (HomotopyCategory.homMk (eEdge.map evM)) := by
      change IsIso ((mapHomotopyCategory evM).map (HomotopyCategory.homMk eEdge))
      infer_instance
    have hca := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map q
      (eEdge.map evM)).1 hIsoMap).1
    have hEdgeEq : SSet.yonedaEquiv.symm (eEdge.map evM).edge = α ≫ evM := by
      rw [Edge.map_edge]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      dsimp only [α]
      rw [Equiv.apply_symm_apply]
    rw [← hEdgeEq]
    exact (isCartesianEdge_iff_shared _ _).2 ((isPCartesianEdge_iff_shared _ _).1 hca)
  open LeanFormalizations.Quasicategories.SimplicialSquareGluing in
  let lower := triangle10 ≫ square
  let upper := triangle01 ≫ square
  have hDiag : stdSimplex.δ 1 ≫ lower = stdSimplex.δ 1 ≫ upper := by
    simp only [lower, upper, ← Category.assoc, δ₁_triangle10, δ₁_triangle01]
  have hSquare := glue_unique lower upper hDiag square rfl rfl
  have hLowerFirst : IsCartesianEdge q (stdSimplex.δ 2 ≫ lower) := by
    rw [← horizontal0_glue lower upper hDiag, ← hSquare, hHoriz0]
    exact ha
  have hLowerLast : IsCartesianEdge q (stdSimplex.δ 0 ≫ lower) := by
    rw [← vertical1_glue lower upper hDiag, ← hSquare]
    exact hVert 1
  have hUpperFirst : IsCartesianEdge q (stdSimplex.δ 2 ≫ upper) := by
    rw [← vertical0_glue lower upper hDiag, ← hSquare]
    exact hVert 0
  have hUpperLong : IsCartesianEdge q (stdSimplex.δ 1 ≫ upper) := by
    rw [← hDiag]
    exact (hq.isCartesianEdge_first_iff_long lower hLowerLast).1 hLowerFirst
  have hUpperBase : upper ≫ q = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ upper ≫ q := by
    have w : triangle01 ≫ fst (Δ[1] : SSet.{v}) Δ[1] = stdSimplex.σ 0 := by
      simp [triangle01]
    change (triangle01 ≫ square) ≫ q = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ (triangle01 ≫ square) ≫ q
    rw [Category.assoc, hSquare_over, w, stdSimplex_δ_zero_comp_σ_zero, Category.comp_id]
  have hLast := hq.isCartesianEdge_last_of_vertical_first_of_long upper hUpperBase hUpperFirst hUpperLong
  rw [← horizontal1_glue lower upper hDiag, ← hSquare, hHoriz1] at hLast
  exact hLast

/-- Each edgewise Cartesian-section property `edgeCartesianProperty p e` is replete (closed under
isomorphism in `Ho(sectionSpace p (𝟙 S))`). -/
theorem isClosedUnderIsomorphisms_edgeCartesianProperty (hp : IsCartesianFibration p)
    (e : (Δ[1] : SSet.{v}) ⟶ S) :
    (edgeCartesianProperty p e).IsClosedUnderIsomorphisms := by
  have hpe : IsCartesianFibration (pullback.snd p e) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp
  refine ⟨fun {a b} i ha ↦ ?_⟩
  rw [edgeCartesianProperty_iff_edgeRestriction p hp e] at ha ⊢
  exact (isClosedUnderIsomorphisms_cartesianSectionProperty (pullback.snd p e) hpe).of_iso
    ((mapHomotopyCategory (edgeRestriction p e)).mapIso i) ha

/-- The full subcategory of Cartesian sections is replete (closed under isomorphism in
`Ho(sectionSpace p (𝟙 S))`). -/
theorem isClosedUnderIsomorphisms_cartesianSectionsProperty (hp : IsCartesianFibration p) :
    (cartesianSectionsProperty p).IsClosedUnderIsomorphisms :=
  ⟨fun i ha e ↦ (isClosedUnderIsomorphisms_edgeCartesianProperty p hp e).of_iso i (ha e)⟩

end EdgeIntersection

/-! ### Section 5: Unconditional interval (`Δ[1]`), simplex (`Δ[n]`), and point (`Δ[0]`) cases -/

section BaseCases

/-- **HTT §5.5.4 (printed p. 483), strongly reflective subcategory**
(scoped for Proposition 5.5.3.17).
A full subcategory `fullSubcategory C P ⊆ C` is strongly reflective if it is reflective
(`IsReflectiveSubcategory P`), replete (`P.IsClosedUnderIsomorphisms`), and presentable
(`IsPresentableQuasicategory.{u, v} (fullSubcategory C P : SSet.{v})`).
Note: for a presentable ∞-category `C`, this is the second description on printed p. 483
("Equivalently, …"); the comparison with "accessible localization" is not yet on `main`. -/
@[expose]
def IsStronglyReflectiveSubcategory {C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory) : Prop :=
  IsReflectiveSubcategory P ∧
    P.IsClosedUnderIsomorphisms ∧
    IsPresentableQuasicategory.{u, v} (fullSubcategory C P : SSet.{v})

private theorem rightAnodyneExtensions_const_last (n : ℕ) :
    LeanFormalizations.Quasicategories.rightAnodyneExtensions
      (SSet.const (X := (Δ[0] : SSet.{v})) (stdSimplex.obj₀Equiv.symm (Fin.last n))) := by
  let A := ULift.{v} (Fin (n + 1))
  let e : (Δ[n] : SSet.{v}) ≅ nerve A :=
    NatIso.ofComponents
      (fun d ↦ Equiv.toIso
        { toFun := fun f ↦
            { obj := fun i ↦ ULift.up ((stdSimplex.objEquiv f).toOrderHom i)
              map := fun {i j} h ↦ homOfLE ((stdSimplex.objEquiv f).toOrderHom.monotone (leOfHom h))
              map_id := fun _ ↦ rfl
              map_comp := fun _ _ ↦ rfl }
          invFun := fun g ↦
            stdSimplex.objEquiv.symm
              (SimplexCategory.Hom.mk ⟨fun i ↦ (g.obj i).down, fun {i j} h ↦ by
                have hle : g.obj i ≤ g.obj j := leOfHom (g.map (homOfLE h))
                exact hle⟩)
          left_inv := fun f ↦ by
            apply stdSimplex.objEquiv.injective; rw [Equiv.apply_symm_apply]
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
          right_inv := fun g ↦ ComposableArrows.ext (fun i ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) })
      (fun _ ↦ by ext f i; rfl)
  let ω : A := ULift.up (Fin.last n)
  have hω : ∀ β : A, β ≤ ω := fun β ↦ Fin.le_last β.down
  let : IsDirected A (· ≤ ·) := ⟨fun a b ↦ ⟨ω, hω a, hω b⟩⟩
  let eTop : (Δ[0] : SSet.{v}) ≅ nerve (UpperSet ω) :=
    { hom := SSet.const (nerveVertex (⟨ω, le_rfl⟩ : UpperSet ω))
      inv := stdSimplex.isTerminalObj₀.from _
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        ext k x i
        exact le_antisymm (x.obj i).property (hω (x.obj i).val) }
  have hRA : LeanFormalizations.Quasicategories.rightAnodyneExtensions
      (SSet.const (X := (Δ[0] : SSet.{v})) (nerveVertex ω)) := by
    have hconst : SSet.const (X := (Δ[0] : SSet.{v})) (nerveVertex ω) =
        eTop.hom ≫ upperSetInclusion ω := by
      dsimp only [eTop]; rw [SSet.const_comp]; rfl
    rw [hconst]
    let : IsIso eTop.hom := Iso.isIso_hom eTop
    exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _
      (MorphismProperty.llp_of_isIso _ _) (rightAnodyneExtensions_upperSetInclusion ω)
  have hFac : SSet.const (X := (Δ[0] : SSet.{v})) (stdSimplex.obj₀Equiv.symm (Fin.last n)) =
      SSet.const (X := (Δ[0] : SSet.{v})) (nerveVertex ω) ≫ e.inv := by
    rw [SSet.const_comp]
    congr 1
  rw [hFac]
  let : IsIso e.inv := Iso.isIso_inv e
  exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _ hRA
    (MorphismProperty.llp_of_isIso _ _)

private theorem eqToHom_pointSectionSpaceIso_fst {E S : SSet.{v}} (p : E ⟶ S)
    {v₁ v₂ : (Δ[0] : SSet.{v}) ⟶ S} (h : v₁ = v₂) :
    eqToHom (congrArg (sectionSpace p) h) ≫ (pointSectionSpaceIso p v₂).hom ≫ pullback.fst p v₂ =
      (pointSectionSpaceIso p v₁).hom ≫ pullback.fst p v₁ := by
  subst h; simp

/-- For any Cartesian fibration `p : X ⟶ Δ[n]`, evaluation of Cartesian sections at the final
vertex `Fin.last n` is a trivial Kan fibration. -/
theorem trivialKanFibrations_cartesianSectionsEvaluation_last (n : ℕ) {X : SSet.{v}}
    {p : X ⟶ Δ[n]} (hp : IsCartesianFibration p) :
    trivialKanFibrations (cartesianSectionsEvaluation p (stdSimplex.obj₀Equiv.symm (Fin.last n))) := by
  let v := stdSimplex.obj₀Equiv.symm (Fin.last n)
  have hTrivRes : trivialKanFibrations
      (cartesianSectionsRestriction p hp (SSet.const (X := (Δ[0] : SSet.{v})) v)) :=
    trivialKanFibrations_cartesianSectionsRestriction_of_rightAnodyne p hp
      (rightAnodyneExtensions_const_last n)
  let p₀ := pullback.snd p (SSet.const (X := (Δ[0] : SSet.{v})) v)
  have hp₀ : IsCartesianFibration p₀ :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) hp
  have htop : cartesianSections p₀ = ⊤ := by
    apply le_antisymm le_top
    have hrange : SSet.Subcomplex.range (𝟙 (sectionSpace p₀ (𝟙 Δ[0]))) = ⊤ := by
      ext d x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
    rw [← hrange]
    refine (range_le_cartesianSections_iff p₀ (𝟙 _)).2 fun _ e ↦ ?_
    have he : e = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [he, SSet.const_comp]
    exact hp₀.isCartesianEdge_const _
  let eSub : (cartesianSections p₀ : SSet.{v}) ≅ sectionSpace p₀ (𝟙 Δ[0]) :=
    Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso _
  let eEval : sectionSpace p₀ (𝟙 Δ[0]) ≅ pullback p (SSet.const (X := (Δ[0] : SSet.{v})) v) :=
    pointSectionSpaceIso p₀ (𝟙 Δ[0]) ≪≫
      { hom := pullback.fst p₀ (𝟙 Δ[0])
        inv := pullback.lift (𝟙 _) p₀ (by simp)
        hom_inv_id := by
          apply pullback.hom_ext
          · simp
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by simp }
  have hfac : cartesianSectionsRestriction p hp (SSet.const v) ≫ eSub.hom ≫ eEval.hom =
      cartesianSectionsEvaluation p v := by
    apply pullback.hom_ext
    · dsimp only [cartesianSectionsEvaluation, eSub, eEval]
      rw [Category.assoc (cartesianSections p).ι,
        comp_strictFiberSectionEvaluation_fst p v (cartesianSections p).ι]
      have hsec : sectionSpaceRestriction (𝟙 Δ[0]) p₀ (𝟙 Δ[0]) =
          eqToHom (congrArg (sectionSpace p₀) (Category.id_comp (𝟙 Δ[0])).symm) := by
        apply (sectionSpaceHomEquiv p₀ _ _).injective
        apply Subtype.ext
        rw [← Category.id_comp (sectionSpaceRestriction _ _ _),
          sectionSpaceHomEquiv_comp_restriction]
        have hcast : ∀ {b₁ b₂ : (Δ[0] : SSet.{v}) ⟶ Δ[0]} (hb : b₁ = b₂)
            (f : sectionSpace p₀ (𝟙 Δ[0]) ⟶ sectionSpace p₀ b₁),
            (sectionSpaceHomEquiv p₀ b₂ _ (f ≫ eqToHom (congrArg (sectionSpace p₀) hb))).val =
              (sectionSpaceHomEquiv p₀ b₁ _ f).val := by
          intro _ _ hb _; subst hb; simp
        rw [← Category.id_comp (eqToHom _), hcast (Category.id_comp (𝟙 Δ[0])).symm,
          id_whiskerRight, Category.id_comp]
      have hEvalFst : (pointSectionSpaceIso p₀ (𝟙 Δ[0])).hom ≫ pullback.fst p₀ (𝟙 Δ[0]) =
          pointSectionEvaluation p₀ (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ pullback.fst p₀ (𝟙 Δ[0] ≫ 𝟙 Δ[0]) := by
        dsimp only [pointSectionEvaluation]
        rw [hsec, Category.assoc,
          eqToHom_pointSectionSpaceIso_fst p₀ (Category.id_comp (𝟙 Δ[0])).symm]
      change (cartesianSectionsRestriction p hp (SSet.const v) ≫
          ((Subcomplex.eqToIso htop).hom ≫ (Subcomplex.topIso _).hom) ≫
          ((pointSectionSpaceIso p₀ (𝟙 Δ[0])).hom ≫ pullback.fst p₀ (𝟙 Δ[0]))) ≫
          pullback.fst p (SSet.const v) = _
      have hSub : (Subcomplex.eqToIso htop).hom ≫ (Subcomplex.topIso _).hom =
          (cartesianSections p₀).ι := rfl
      rw [hSub, hEvalFst, ← Category.assoc, ← Category.assoc,
        Category.assoc (cartesianSectionsRestriction p hp (SSet.const v) ≫ (cartesianSections p₀).ι),
        pointSectionEvaluation_fst_eq_family p₀ (𝟙 Δ[0]) (𝟙 Δ[0]),
        id_whiskerRight, Category.id_comp, Category.assoc,
        cartesianSectionsRestriction_ι_family p hp (SSet.const v),
        ← Category.assoc]
      congr 1
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hfac]
  exact trivialKanFibrations.comp_mem _ _ hTrivRes
    (trivialKanFibrations.of_isIso (eSub.hom ≫ eEval.hom))

/-- For any Cartesian fibration `p : M ⟶ Δ[1]`, evaluation of Cartesian sections at `{1}` is a
trivial Kan fibration (HTT Proposition 5.5.3.17, proof). -/
theorem trivialKanFibrations_cartesianSectionsEvaluation_one {M : SSet.{v}}
    {p : M ⟶ Δ[1]} (hp : IsCartesianFibration p) :
    trivialKanFibrations (cartesianSectionsEvaluation p (stdSimplex.obj₀Equiv.symm 1)) :=
  trivialKanFibrations_cartesianSectionsEvaluation_last 1 hp

/-- **Unconditional presentability of Cartesian sections over any `Δ[n]`.**
For any presentable fibration `p : X ⟶ Δ[n]`, `cartesianSections p` is presentable (via the
trivial Kan fibration to the terminal fiber `X_{Fin.last n}`). -/
theorem isPresentableQuasicategory_cartesianSections_stdSimplex (n : ℕ) {X : SSet.{v}}
    {p : X ⟶ Δ[n]} (hp : IsPresentableFibration.{u, v} p) :
    IsPresentableQuasicategory.{u, v} (cartesianSections p : SSet.{v}) := by
  let : (cartesianSections p : SSet.{v}).Quasicategory := hp.quasicategory_cartesianSections
  let : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) (stdSimplex.obj₀Equiv.symm (Fin.last n)))).Quasicategory :=
    hp.quasicategory_strictFiber (stdSimplex.obj₀Equiv.symm (Fin.last n))
  have hCat : SSet.categoricalEquivalences
      (cartesianSectionsEvaluation p (stdSimplex.obj₀Equiv.symm (Fin.last n))) :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸
        trivialKanFibrations_cartesianSectionsEvaluation_last n hp.isCartesian)
  exact (isPresentableQuasicategory_iff_of_categoricalEquivalences hCat).2
    (hp.fiberPresentable (stdSimplex.obj₀Equiv.symm (Fin.last n)))

/-- **Unconditional presentability of Cartesian sections over `Δ[1]`** (HTT Proposition 5.5.3.17). -/
theorem isPresentableQuasicategory_cartesianSections_interval {M : SSet.{v}}
    {p : M ⟶ Δ[1]} (hp : IsPresentableFibration.{u, v} p) :
    IsPresentableQuasicategory.{u, v} (cartesianSections p : SSet.{v}) :=
  isPresentableQuasicategory_cartesianSections_stdSimplex 1 hp

/-- **Unconditional reflectivity of Cartesian sections over `Δ[1]`** (HTT Lemma 5.5.3.16). -/
theorem isReflectiveSubcategory_cartesianSections_interval {M : SSet.{v}}
    {p : M ⟶ Δ[1]} (hp : IsCartesianFibration p) :
    IsReflectiveSubcategory (cartesianSectionsProperty p) := by
  rw [cartesianSectionsProperty_eq_cartesianSectionProperty p hp]
  exact isReflectiveSubcategory_cartesianSections p hp

/-- **Unconditional Clause (2) of HTT Proposition 5.5.3.17 for `S = Δ[1]`.**
For any presentable fibration `p : M ⟶ Δ[1]`, `cartesianSections p` is a strongly reflective
(reflective, replete, and presentable) subcategory of `sectionSpace p (𝟙 Δ[1])`. -/
theorem isStronglyReflectiveSubcategory_cartesianSections_interval {M : SSet.{v}}
    {p : M ⟶ Δ[1]} (hp : IsPresentableFibration.{u, v} p) :
    IsStronglyReflectiveSubcategory.{u, v} (cartesianSectionsProperty p) :=
  ⟨isReflectiveSubcategory_cartesianSections_interval hp.isCartesian,
    isClosedUnderIsomorphisms_cartesianSectionsProperty p hp.isCartesian,
    isPresentableQuasicategory_cartesianSections_interval hp⟩

/-- **Unconditional Clause (1) of HTT Proposition 5.5.3.17 for `S = Δ[0]`.**
For any presentable fibration `p : X ⟶ Δ[0]`, `sectionSpace p (𝟙 Δ[0])` is presentable. -/
theorem isPresentableQuasicategory_sectionSpace_point {X : SSet.{v}}
    {p : X ⟶ Δ[0]} (hp : IsPresentableFibration.{u, v} p) :
    IsPresentableQuasicategory.{u, v} (sectionSpace p (𝟙 Δ[0])) := by
  let : (sectionSpace p (𝟙 Δ[0])).Quasicategory := hp.quasicategory_sectionSpace
  let : (pullback p (SSet.const (X := (Δ[0] : SSet.{v})) (stdSimplex.obj₀Equiv.symm 0))).Quasicategory :=
    hp.quasicategory_strictFiber (stdSimplex.obj₀Equiv.symm 0)
  have hconst : (𝟙 (Δ[0] : SSet.{v})) = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  let e : sectionSpace p (𝟙 Δ[0]) ≅
      pullback p (SSet.const (X := (Δ[0] : SSet.{v})) (stdSimplex.obj₀Equiv.symm 0)) :=
    pointSectionSpaceIso p (𝟙 Δ[0]) ≪≫
      eqToIso (congrArg (fun g : (Δ[0] : SSet.{v}) ⟶ Δ[0] ↦ pullback p g) hconst)
  exact (hp.fiberPresentable (stdSimplex.obj₀Equiv.symm 0)).of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e.inv)

/-- **Unconditional Clause (2) of HTT Proposition 5.5.3.17 for `S = Δ[0]`.**
For any presentable fibration `p : X ⟶ Δ[0]`, `cartesianSections p` is a strongly reflective
subcategory of `sectionSpace p (𝟙 Δ[0])` (in fact all sections are Cartesian). -/
theorem isStronglyReflectiveSubcategory_cartesianSections_point {X : SSet.{v}}
    {p : X ⟶ Δ[0]} (hp : IsPresentableFibration.{u, v} p) :
    IsStronglyReflectiveSubcategory.{u, v} (cartesianSectionsProperty p) := by
  have htop : cartesianSections p = ⊤ := by
    apply le_antisymm le_top
    have hrange : SSet.Subcomplex.range (𝟙 (sectionSpace p (𝟙 Δ[0]))) = ⊤ := by
      ext d x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
    rw [← hrange]
    refine (range_le_cartesianSections_iff p (𝟙 _)).2 fun _ e ↦ ?_
    have he : e = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [he, SSet.const_comp]
    exact hp.isCartesian.isCartesianEdge_const _
  let : (sectionSpace p (𝟙 Δ[0])).Quasicategory := hp.quasicategory_sectionSpace
  refine ⟨?_, isClosedUnderIsomorphisms_cartesianSectionsProperty p hp.isCartesian,
    isPresentableQuasicategory_cartesianSections_stdSimplex 0 hp⟩
  apply isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism
  intro x
  have hx : cartesianSectionsProperty p (HomotopyCategory.mk x) := by
    have hm : x ∈ (cartesianSections p).obj (op ⦋0⦌) := by rw [htop]; trivial
    exact (mem_fullSubcategory_obj_zero _ x).1 hm
  refine ⟨SSet.const x, by simp, (isLocalizationMorphism_iff _ _).2 ⟨by simpa using hx, fun z _ ↦ ?_⟩⟩
  rw [homotopyEnrichmentEdge_const]
  change IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (𝟙 _) _)
  rw [eHomWhiskerRight_id]
  infer_instance

end BaseCases

/-! ### Section 6: Assembly of HTT Proposition 5.5.3.17 -/

section Assembly

/-- **HTT Proposition 5.5.3.17(1) assembly.**
Given a presentable fibration `p : X ⟶ S` over a `u`-small simplicial set `S`, local smallness
(`isLocallySmallQuasicategory_sectionSpace`) and small cocompleteness (`admitsSmallColimits_sectionSpace`)
are proved unconditionally; adding the accessibility output of HTT Corollary 5.4.7.17 yields
presentability of `sectionSpace p (𝟙 S)`. -/
theorem isPresentableQuasicategory_sectionSpace_of_exists_isKappaAccessible
    {X S : SSet.{v}} {p : X ⟶ S} (hp : IsPresentableFibration.{u, v} p)
    [FunctorToTypes.Small.{u} S]
    (hAcc : ∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{v, u, u} (sectionSpace p (𝟙 S)) κ) :
    IsPresentableQuasicategory.{u, v} (sectionSpace p (𝟙 S)) :=
  ⟨⟨hp.isLocallySmallQuasicategory_sectionSpace, hAcc⟩, hp.admitsSmallColimits_sectionSpace⟩

/-- **HTT Proposition 5.5.3.17(2) assembly.**
Follows Lurie's edge-intersection proof:
1. Each edge `e : Δ[1] ⟶ S` yields a pulled-back presentable fibration `p_e = pullback.snd p e`
   (`IsPresentableFibration.pullback`), whose Cartesian sections are unconditionally strongly
   reflective (`isStronglyReflectiveSubcategory_cartesianSections_interval`).
2. `θ_e = edgeRestriction p e` unconditionally preserves all `u`-small colimits
   (`preservesSmallColimits_edgeRestriction`) and all fiberwise-admitted limits
   (`preservesLimitDiagram_sectionSpaceBaseChange`), and satisfies
   `edgeCartesianProperty p e x ↔ cartesianSectionsProperty p_e (θ_e(x))`.
3. `cartesianSectionsProperty p` is the `u`-small intersection over all `e : Δ[1] ⟶ S`
   (`small_edges_of_small`, `cartesianSectionsProperty_iff_forall_edge`) of `edgeCartesianProperty p e`.

The upstream premises not yet mounted on `origin/main` are stated explicitly:
- `hAcc` and `hAccEdge`: accessibility of the section spaces (HTT Corollary 5.4.7.17);
- `hLeft`: existence of a left adjoint to `θ_e = edgeRestriction p e` (HTT Corollary 5.5.2.9,
  from limit preservation and accessibility);
- `h17`: preimage of a strongly reflective subcategory under a right adjoint `g` between
  presentable ∞-categories (HTT Lemma 5.5.4.17);
- `hInter`: small intersection of strongly reflective subcategories (HTT Lemma 5.5.4.18). -/
theorem isStronglyReflectiveSubcategory_cartesianSections_of_upstream
    {X S : SSet.{v}} {p : X ⟶ S} (hp : IsPresentableFibration.{u, v} p)
    [FunctorToTypes.Small.{u} S]
    (hAcc : ∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{v, u, u} (sectionSpace p (𝟙 S)) κ)
    (hAccEdge : ∀ e : (Δ[1] : SSet.{v}) ⟶ S,
      ∃ κ : Cardinal.{u},
        IsKappaAccessibleQuasicategory.{v, u, u} (sectionSpace (pullback.snd p e) (𝟙 Δ[1])) κ)
    (hLeft : ∀ e : (Δ[1] : SSet.{v}) ⟶ S,
      ∃ L, IsQuasicategoryLeftAdjoint L (edgeRestriction p e))
    (h17 : ∀ {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C},
      IsPresentableQuasicategory.{u, v} C → IsPresentableQuasicategory.{u, v} D →
      IsQuasicategoryLeftAdjoint f g → ∀ P : ObjectProperty C.HomotopyCategory,
      IsStronglyReflectiveSubcategory.{u, v} P →
      IsStronglyReflectiveSubcategory.{u, v} (P.inverseImage (mapHomotopyCategory g)))
    (hInter : ∀ {I : Type v} [Small.{u} I]
      (P : I → ObjectProperty (sectionSpace p (𝟙 S)).HomotopyCategory),
      IsPresentableQuasicategory.{u, v} (sectionSpace p (𝟙 S)) →
      (∀ i, IsStronglyReflectiveSubcategory.{u, v} (P i)) →
      IsStronglyReflectiveSubcategory.{u, v} (fun x ↦ ∀ i, P i x)) :
    IsStronglyReflectiveSubcategory.{u, v} (cartesianSectionsProperty p) := by
  have hPresC : IsPresentableQuasicategory.{u, v} (sectionSpace p (𝟙 S)) :=
    isPresentableQuasicategory_sectionSpace_of_exists_isKappaAccessible hp hAcc
  have hSmallEdges : Small.{u} ((Δ[1] : SSet.{v}) ⟶ S) := small_edges_of_small
  have hEdgeStrong (e : (Δ[1] : SSet.{v}) ⟶ S) :
      IsStronglyReflectiveSubcategory.{u, v} (edgeCartesianProperty p e) := by
    have hpe : IsPresentableFibration.{u, v} (pullback.snd p e) := hp.pullback e
    have : FunctorToTypes.Small.{u} (Δ[1] : SSet.{v}) := small_stdSimplex' ⦋1⦌
    let : (sectionSpace p (𝟙 S)).Quasicategory := hp.quasicategory_sectionSpace
    let : (sectionSpace (pullback.snd p e) (𝟙 Δ[1])).Quasicategory :=
      hpe.quasicategory_sectionSpace
    have hPresEdge : IsPresentableQuasicategory.{u, v} (sectionSpace (pullback.snd p e) (𝟙 Δ[1])) :=
      isPresentableQuasicategory_sectionSpace_of_exists_isKappaAccessible hpe (hAccEdge e)
    obtain ⟨L, hL⟩ := hLeft e
    have hEq : edgeCartesianProperty p e =
        (cartesianSectionsProperty (pullback.snd p e)).inverseImage
          (mapHomotopyCategory (edgeRestriction p e)) := by
      ext x
      exact edgeCartesianProperty_iff_cartesianSectionsProperty_edgeRestriction p hp.isCartesian e x
    rw [hEq]
    exact h17 hPresEdge hPresC hL (cartesianSectionsProperty (pullback.snd p e))
      (isStronglyReflectiveSubcategory_cartesianSections_interval hpe)
  exact hInter (edgeCartesianProperty p) hPresC hEdgeStrong

/-- **HTT Proposition 5.5.3.17 (two-clause assembly modulo upstream §5.4.7 / §5.5.2 / §5.5.4).** -/
theorem proposition_5_5_3_17_of_upstream
    {X S : SSet.{v}} {p : X ⟶ S} (hp : IsPresentableFibration.{u, v} p)
    [FunctorToTypes.Small.{u} S]
    (hAcc : ∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{v, u, u} (sectionSpace p (𝟙 S)) κ)
    (hAccEdge : ∀ e : (Δ[1] : SSet.{v}) ⟶ S,
      ∃ κ : Cardinal.{u},
        IsKappaAccessibleQuasicategory.{v, u, u} (sectionSpace (pullback.snd p e) (𝟙 Δ[1])) κ)
    (hLeft : ∀ e : (Δ[1] : SSet.{v}) ⟶ S,
      ∃ L, IsQuasicategoryLeftAdjoint L (edgeRestriction p e))
    (h17 : ∀ {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C},
      IsPresentableQuasicategory.{u, v} C → IsPresentableQuasicategory.{u, v} D →
      IsQuasicategoryLeftAdjoint f g → ∀ P : ObjectProperty C.HomotopyCategory,
      IsStronglyReflectiveSubcategory.{u, v} P →
      IsStronglyReflectiveSubcategory.{u, v} (P.inverseImage (mapHomotopyCategory g)))
    (hInter : ∀ {I : Type v} [Small.{u} I]
      (P : I → ObjectProperty (sectionSpace p (𝟙 S)).HomotopyCategory),
      IsPresentableQuasicategory.{u, v} (sectionSpace p (𝟙 S)) →
      (∀ i, IsStronglyReflectiveSubcategory.{u, v} (P i)) →
      IsStronglyReflectiveSubcategory.{u, v} (fun x ↦ ∀ i, P i x)) :
    IsPresentableQuasicategory.{u, v} (sectionSpace p (𝟙 S)) ∧
      IsStronglyReflectiveSubcategory.{u, v} (cartesianSectionsProperty p) :=
  ⟨isPresentableQuasicategory_sectionSpace_of_exists_isKappaAccessible hp hAcc,
    isStronglyReflectiveSubcategory_cartesianSections_of_upstream hp hAcc hAccEdge hLeft h17 hInter⟩

end Assembly

end
end HigherToposTheory.PresentableSectionLocalization
