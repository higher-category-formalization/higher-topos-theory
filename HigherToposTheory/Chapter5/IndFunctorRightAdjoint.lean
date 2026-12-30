module

public import HigherToposTheory.Chapter5.IndFreeCocompletion
public import HigherToposTheory.Chapter5.IndYonedaColimits
public import HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.FilteredHFinal
import HigherToposTheory.Chapter5.IndOrdinaryCategories
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter5.RightExactUniverse
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Right adjoints of the functors `Ind_κ(f)`

[HTT Proposition 5.3.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=427), April 2017,
printed p. 409, and the construction of `Ind_κ(f)` on printed p. 408.

Let `f : C ⟶ C'` be a functor between small `∞`-categories and `κ` a regular cardinal. By HTT
Proposition 5.3.5.10 there is a `κ`-continuous functor `Ind_κ(f) : Ind_κ(C) ⟶ Ind_κ(C')`, unique up
to homotopy, which makes the left square commute up to homotopy:
```
  C ----j----> Ind_κ(C) ------> P(C)
  |               |              |
  f            Ind_κ(f)         P(f)
  v               v              v
  C' ---j'---> Ind_κ(C') -----> P(C')
```
`IsIndFunctor f hκ F` says that `F` is such a functor. The right square then commutes as well, where
`P(f)` is the extension of `f` which preserves small colimits (`isIndFunctor_iff_areHomotopic_ι`).

* `exists_isIndFunctor`, `IsIndFunctor.areHomotopic`: existence and uniqueness up to homotopy. The
  space of all choices is contractible (`extensionSpace_indFunctor_contractibleKan`).
* `isIndFunctor_id`, `IsIndFunctor.comp`: compatibility with identities and composition.
* `IsIndFunctor.isKappaRightExact_tfae` is Proposition 5.3.5.13: `f` is `κ`-right exact, if and only
  if composition with `f` carries `Ind_κ(C')` to `Ind_κ(C)`, if and only if `Ind_κ(f)` has a right
  adjoint.
* `IsIndFunctor.isQuasicategoryLeftAdjoint_restriction`: in this case the restriction
  `Ind_κ(C') ⟶ Ind_κ(C)` of the composition with `f` is a right adjoint of `Ind_κ(f)`. Up to
  homotopy it is the only one (`IsIndFunctor.areHomotopic_rightAdjoint_ι`).

For (2) ⇒ (3) the adjunction between `P(f)` and the composition with `f` (HTT Proposition 5.2.6.3)
is restricted to the full subcategories of Ind-objects. For the converse the printed proof
represents an object `X` of `Ind_κ(C')` by a functor to `Sᵒᵖ`. Here the same argument is formulated
with right fibrations. A left adjoint `F` is `κ`-right exact, since the `∞`-category
`Ind_κ(C) ×_{Ind_κ(C')} Ind_κ(C')_{/X}` has a final object. The Yoneda embedding `j` is `κ`-right
exact, hence so is `j ≫ F`, which is homotopic to `f ≫ j'`. So `C ×_{Ind_κ(C')} Ind_κ(C')_{/X}` is
`κ`-filtered. This is, up to equivalence, the total space of the right fibration over `C` classified
by the composition of `X` with `f`.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (rightFibrations quasicategory_ulift_iff)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- A functor with a right adjoint is `κ`-right exact for every regular cardinal `κ`. -/
theorem IsQuasicategoryLeftAdjoint.isKappaRightExact {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] {F : A ⟶ B} {G : B ⟶ A} (adj : IsQuasicategoryLeftAdjoint F G)
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) : IsKappaRightExact F κ := by
  refine isKappaRightExact_of_isKappaFiltered_pullback_simplicialOvercategoryProjection hκ F
    fun y ↦ ?_
  let r := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ B)
  obtain ⟨hr, z, hz⟩ := (exists_rightAdjoint_iff_pullback_preservesRepresentability F).1 ⟨G, adj⟩
    (IsPullback.of_hasPullback F r).flip (isRepresentableRightFibration_pointOvercategory y)
  have : InnerFibration (pullback.fst F r) := ⟨by
    rintro _ _ _ @⟨n, i, hi, _⟩
    exact hr (n + 1) i hi⟩
  have : (pullback F r).Quasicategory := quasicategory_of_innerFibration (pullback.fst F r)
  exact isKappaFiltered_of_isFinal hκ z hz

/-- Composites of `κ`-continuous functors are `κ`-continuous. -/
private theorem isSmallKappaContinuous_comp {X Y Z : SSet.{u + 1}} {κ : Cardinal.{v}} {F : X ⟶ Y}
    {G : Y ⟶ Z} (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hG : IsSmallKappaContinuous.{u + 1, v, u} G κ) :
    IsSmallKappaContinuous.{u + 1, v, u} (F ≫ G) κ :=
  ⟨hF.domain, hG.codomain, fun hK c hc ↦ (congrArg IsColimitDiagram (Category.assoc c F G)).mp
    (hG.preserves_colimit hK _ (hF.preserves_colimit hK c hc))⟩

/-- `κ`-continuity is invariant under homotopy. -/
private theorem isSmallKappaContinuous_of_areHomotopic {X Y : SSet.{u + 1}} {κ : Cardinal.{v}}
    {F G : X ⟶ Y} (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ) (h : AreHomotopic F G) :
    IsSmallKappaContinuous.{u + 1, v, u} G κ :=
  have := hF.codomain
  ⟨hF.domain, hF.codomain, fun hK c hc ↦
    (isColimitDiagram_iff_of_areHomotopic (h.comp_left c)).1 (hF.preserves_colimit hK c hc)⟩

variable {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory] {κ : Cardinal.{v}}

/-! ### The functor `Ind_κ(f)` -/

/-- `F : Ind_κ(C) ⟶ Ind_κ(C')` is a model of `Ind_κ(f)`: it preserves small `κ`-filtered colimits,
and on `C` it agrees with `f : C ⟶ C'` up to homotopy. -/
structure IsIndFunctor (f : C ⟶ C') (hκ : κ.IsRegular)
    (F : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects C' κ : SSet.{u + 1})) : Prop where
  isSmallKappaContinuous : IsSmallKappaContinuous.{u + 1, v, u} F κ
  areHomotopic_yoneda : AreHomotopic (indYonedaEmbedding C κ hκ ≫ F)
    ((SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding C' κ hκ)

/-- `κ`-continuous functors out of `Ind_κ(C)` are homotopic if their restrictions to `C` are. -/
theorem areHomotopic_of_isSmallKappaContinuous_indObjects (hκ : κ.IsRegular) {D : SSet.{u + 1}}
    (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    {F F' : (indObjects C κ : SSet.{u + 1}) ⟶ D} (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hF' : IsSmallKappaContinuous.{u + 1, v, u} F' κ)
    (h : AreHomotopic (indYonedaEmbedding C κ hκ ≫ F) (indYonedaEmbedding C κ hκ ≫ F')) :
    AreHomotopic F F' :=
  have := hD.quasicategory
  (isFreeCocompletion_indYonedaEmbedding C hκ).areHomotopic_of_comp
    ((admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).2 hD)
    ((preservesColimitsIndexedBy_smallFilteredShapes_iff hF.domain F).2 hF)
    ((preservesColimitsIndexedBy_smallFilteredShapes_iff hF.domain F').2 hF') h

/-- `Ind_κ(f)` exists. -/
theorem exists_isIndFunctor (f : C ⟶ C') (hκ : κ.IsRegular) : ∃ F, IsIndFunctor f hκ F := by
  obtain ⟨F, hF, h⟩ := (isFreeCocompletion_indYonedaEmbedding C hκ).exists_extension
    (admitsColimitsIndexedBy_indObjects C' hκ)
    (g := (SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding C' κ hκ)
    fun _ _ h ↦ (Set.notMem_empty _ h).elim
  exact ⟨F, (preservesColimitsIndexedBy_smallFilteredShapes_iff
    (hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ) F).1 hF, h⟩

/-- The space of models of `Ind_κ(f)`, each with its coherent isomorphism from `j ≫ F` to `f ≫ j'`,
is a contractible Kan complex: `Ind_κ(f)` is well defined up to contractible ambiguity. -/
theorem extensionSpace_indFunctor_contractibleKan (f : C ⟶ C') (hκ : κ.IsRegular) :
    let E := extensionSpace (smallFilteredShapes.{u, u + 1, v} κ) (indYonedaEmbedding C κ hκ)
      ((SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding C' κ hκ)
    E.KanComplex ∧ trivialKanFibrations (terminal.from E) :=
  (isFreeCocompletion_indYonedaEmbedding C hκ).extensionSpace_contractibleKan
    (admitsColimitsIndexedBy_indObjects C' hκ) fun _ _ h ↦ (Set.notMem_empty _ h).elim

/-- The identity is a model of `Ind_κ(𝟙 C)`. -/
theorem isIndFunctor_id (hκ : κ.IsRegular) :
    IsIndFunctor (𝟙 C) hκ (𝟙 (indObjects C κ : SSet.{u + 1})) where
  isSmallKappaContinuous := (preservesColimitsIndexedBy_smallFilteredShapes_iff
    (hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ) _).1 (.id _ _)
  areHomotopic_yoneda := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact .refl _

namespace IsIndFunctor

variable {f : C ⟶ C'} {hκ : κ.IsRegular}
  {F : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects C' κ : SSet.{u + 1})}

/-- `Ind_κ(f)` is unique up to homotopy. -/
theorem areHomotopic (hF : IsIndFunctor f hκ F)
    {F' : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects C' κ : SSet.{u + 1})}
    (hF' : IsIndFunctor f hκ F') : AreHomotopic F F' :=
  areHomotopic_of_isSmallKappaContinuous_indObjects hκ
    (hasSmallKappaFilteredColimits_indObjects_indKanExtension C' κ hκ) hF.isSmallKappaContinuous
    hF'.isSmallKappaContinuous (hF.areHomotopic_yoneda.trans hF'.areHomotopic_yoneda.symm)

/-- A functor homotopic to a model of `Ind_κ(f)` is a model of `Ind_κ(f)`. -/
theorem of_areHomotopic (hF : IsIndFunctor f hκ F)
    {F' : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects C' κ : SSet.{u + 1})}
    (h : AreHomotopic F F') : IsIndFunctor f hκ F' where
  isSmallKappaContinuous := isSmallKappaContinuous_of_areHomotopic hF.isSmallKappaContinuous h
  areHomotopic_yoneda := (h.symm.comp_left _).trans hF.areHomotopic_yoneda

/-- `Ind_κ(f) ≫ Ind_κ(f')` is a model of `Ind_κ(f ≫ f')`. -/
theorem comp (hF : IsIndFunctor f hκ F) {C'' : SSet.{u}} [C''.Quasicategory] {f' : C' ⟶ C''}
    {F' : (indObjects C' κ : SSet.{u + 1}) ⟶ (indObjects C'' κ : SSet.{u + 1})}
    (hF' : IsIndFunctor f' hκ F') : IsIndFunctor (f ≫ f') hκ (F ≫ F') where
  isSmallKappaContinuous :=
    isSmallKappaContinuous_comp hF.isSmallKappaContinuous hF'.isSmallKappaContinuous
  areHomotopic_yoneda := by
    have h := hF'.areHomotopic_yoneda.comp_left ((SSet.uliftFunctor.{u + 1, u}).map f)
    rw [← Category.assoc, ← Category.assoc] at h
    rw [← Category.assoc, Functor.map_comp]
    exact (hF.areHomotopic_yoneda.comp_right F').trans h

end IsIndFunctor

/-- **`Ind_κ(f)` as a restriction of `P(f)`.** Let `Pf : P(C) ⟶ P(C')` preserve small colimits and
agree with `f` on representable presheaves. Then `F` is a model of `Ind_κ(f)` if and only if `F` is
the restriction of `Pf` to Ind-objects, up to homotopy. -/
theorem isIndFunctor_iff_areHomotopic_ι {f : C ⟶ C'} (hκ : κ.IsRegular)
    {F : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects C' κ : SSet.{u + 1})}
    {Pf : printedPresheaves C ⟶ printedPresheaves C'}
    (hPf : PresheafUniversalProperty.PreservesSmallColimits Pf)
    (hy : AreHomotopic (printedYonedaEmbedding C ≫ Pf)
      ((SSet.uliftFunctor.{u + 1, u}).map f ≫ printedYonedaEmbedding C')) :
    IsIndFunctor f hκ F ↔
      AreHomotopic (F ≫ (indObjects C' κ).ι) ((indObjects C κ).ι ≫ Pf) := by
  have hι := isSmallKappaContinuous_indObjects_ι C κ hκ
  have hι' := isSmallKappaContinuous_indObjects_ι C' κ hκ
  have := hι'.codomain
  have hP : HasSmallKappaFilteredColimits.{u + 1, v, u} (printedPresheaves C') κ :=
    ⟨hι'.codomain, hκ, fun _ p ↦ exists_colimitDiagram_functorSpaces p⟩
  have hR : IsSmallKappaContinuous.{u + 1, v, u} ((indObjects C κ).ι ≫ Pf) κ :=
    ⟨hι.domain, hι'.codomain, fun hK c hc ↦
      (congrArg IsColimitDiagram (Category.assoc c _ Pf)).mp (hPf _ (hι.preserves_colimit hK c hc))⟩
  have hyR : AreHomotopic (indYonedaEmbedding C κ hκ ≫ (indObjects C κ).ι ≫ Pf)
      (((SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding C' κ hκ) ≫
        (indObjects C' κ).ι) := by
    rwa [← Category.assoc, indYonedaEmbedding_ι, Category.assoc, indYonedaEmbedding_ι]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨⟨hι.domain, inferInstance, fun hK c hc ↦ ?_⟩, ?_⟩⟩
  · refine areHomotopic_of_isSmallKappaContinuous_indObjects hκ hP
      (isSmallKappaContinuous_comp h.isSmallKappaContinuous hι') hR ?_
    rw [← Category.assoc]
    exact (h.areHomotopic_yoneda.comp_right _).trans hyR.symm
  · refine isColimitDiagram_of_fullSubcategory _ _ ?_
    exact (congrArg IsColimitDiagram (Category.assoc c F _)).mpr
      ((isSmallKappaContinuous_of_areHomotopic hR h.symm).preserves_colimit hK c hc)
  · refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
    rw [Category.assoc]
    exact (h.comp_left _).trans hyR

/-- A functor `P(C) ⟶ P(C')` which preserves small colimits and agrees with `f` on representable
presheaves carries Ind-objects to Ind-objects, and its restriction is a model of `Ind_κ(f)`. -/
theorem exists_isIndFunctor_restriction (f : C ⟶ C') (hκ : κ.IsRegular)
    {Pf : printedPresheaves C ⟶ printedPresheaves C'}
    (hPf : PresheafUniversalProperty.PreservesSmallColimits Pf)
    (hy : AreHomotopic (printedYonedaEmbedding C ≫ Pf)
      ((SSet.uliftFunctor.{u + 1, u}).map f ≫ printedYonedaEmbedding C')) :
    ∃ F, F ≫ (indObjects C' κ).ι = (indObjects C κ).ι ≫ Pf ∧ IsIndFunctor f hκ F := by
  have := (isSmallKappaContinuous_indObjects_ι C' κ hκ).codomain
  obtain ⟨F, hF⟩ := exists_isIndFunctor f hκ
  have h := (isIndFunctor_iff_areHomotopic_ι hκ hPf hy).1 hF
  have hle : Subcomplex.range ((indObjects C κ).ι ≫ Pf) ≤ indObjects C' κ := by
    refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
    obtain ⟨e⟩ := h.nonempty_iso_app x
    exact (isIndObject_iff_of_iso e).1
      ((mem_indObjects_obj_zero C' κ _).1 (F.app (op ⦋0⦌) x).property)
  have hι := Subcomplex.lift_ι ((indObjects C κ).ι ≫ Pf) hle
  refine ⟨Subcomplex.lift _ hle, hι, (isIndFunctor_iff_areHomotopic_ι hκ hPf hy).2 ?_⟩
  rw [hι]
  exact .refl _

/-! ### Proposition 5.3.5.13 -/

namespace IsIndFunctor

variable {f : C ⟶ C'} {hκ : κ.IsRegular}
  {F : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects C' κ : SSet.{u + 1})}

/-- **HTT Proposition 5.3.5.13**, the last assertion. If composition with `f` restricts to a functor
`g : Ind_κ(C') ⟶ Ind_κ(C)`, then `g` is a right adjoint of `Ind_κ(f)`. -/
theorem isQuasicategoryLeftAdjoint_restriction (hF : IsIndFunctor f hκ F)
    {g : (indObjects C' κ : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1})}
    (hg : g ≫ (indObjects C κ).ι = (indObjects C' κ).ι ≫
      (pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map f))).app spaces.{u}) :
    IsQuasicategoryLeftAdjoint F g := by
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (printedPresheaves C').Quasicategory := functorSimplicialSet_quasicategory _ spaces
  obtain ⟨Pf, adj, hPf, hy⟩ := exists_presheafRestriction_leftAdjoint f
  obtain ⟨F', hF', hF''⟩ := exists_isIndFunctor_restriction f hκ hPf hy
  exact (adj.restrict_fullSubcategories hF' hg).of_areHomotopic_left (hF''.areHomotopic hF)

/-- **HTT Proposition 5.3.5.13**, (3) ⇒ (1). If `Ind_κ(f)` has a right adjoint, then `f` is
`κ`-right exact. -/
theorem isKappaRightExact_of_isQuasicategoryLeftAdjoint (hF : IsIndFunctor f hκ F)
    {g : (indObjects C' κ : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1})}
    (adj : IsQuasicategoryLeftAdjoint F g) : IsKappaRightExact f κ := by
  have h : IsKappaRightExact
      ((SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding C' κ hκ) κ :=
    ((isKappaRightExact_yoneda_indObjects hκ (indYonedaEmbedding_ι C κ hκ)).comp
      (adj.isKappaRightExact hκ)).of_functionSpaceIsoClass_eq
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hF.areHomotopic_yoneda)
  refine (isKappaRightExact_iff_forall_isIndObject_restrict hκ f).2 fun X hX ↦ ?_
  exact (isKappaFiltered_pullback_overcategory_iff_isIndObject_restrict f
    (isFullyFaithful_fullSubcategory_ι _) (indYonedaEmbedding_ι C' κ hκ)
    (⟨X, (mem_indObjects_obj_zero C' κ X).2 hX⟩ : (indObjects C' κ : SSet.{u + 1}) _⦋0⦌) κ).1
      (h.isKappaFiltered_pullback_simplicialOvercategoryProjection _)

/-- **HTT Proposition 5.3.5.13.** Let `f : C ⟶ C'` be a functor between small `∞`-categories and `κ`
a regular cardinal. The following are equivalent:
1. `f` is `κ`-right exact;
2. the functor `P(C') ⟶ P(C)` given by composition with `f` restricts to a functor
   `Ind_κ(C') ⟶ Ind_κ(C)`;
3. `Ind_κ(f)` has a right adjoint.

By `isQuasicategoryLeftAdjoint_restriction`, the functor in (2) is a right adjoint as in (3). -/
theorem isKappaRightExact_tfae (hF : IsIndFunctor f hκ F) :
    [IsKappaRightExact f κ,
      ∃ g : (indObjects C' κ : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1}),
        g ≫ (indObjects C κ).ι = (indObjects C' κ).ι ≫
          (pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map f))).app spaces.{u},
      ∃ g : (indObjects C' κ : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1}),
        IsQuasicategoryLeftAdjoint F g].TFAE := by
  tfae_have 1 ↔ 2 := isKappaRightExact_iff_exists_indObjects_restriction hκ f
  tfae_have 2 → 3 := fun ⟨g, hg⟩ ↦ ⟨g, hF.isQuasicategoryLeftAdjoint_restriction hg⟩
  tfae_have 3 → 1 := fun ⟨_, adj⟩ ↦ hF.isKappaRightExact_of_isQuasicategoryLeftAdjoint adj
  tfae_finish

/-- Every right adjoint of `Ind_κ(f)` is given by composition of presheaves with `f`, up to
homotopy. -/
theorem areHomotopic_rightAdjoint_ι (hF : IsIndFunctor f hκ F)
    {g : (indObjects C' κ : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1})}
    (adj : IsQuasicategoryLeftAdjoint F g) :
    AreHomotopic (g ≫ (indObjects C κ).ι) ((indObjects C' κ).ι ≫
      (pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map f))).app spaces.{u}) := by
  obtain ⟨g', hg'⟩ := (isKappaRightExact_iff_exists_indObjects_restriction hκ f).1
    (hF.isKappaRightExact_of_isQuasicategoryLeftAdjoint adj)
  rw [← hg']
  exact (adj.areHomotopic_rightAdjoint
    (hF.isQuasicategoryLeftAdjoint_restriction hg')).comp_right _

end IsIndFunctor

end

end HigherToposTheory
