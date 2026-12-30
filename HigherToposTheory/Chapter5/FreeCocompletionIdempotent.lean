module

public import HigherToposTheory.Chapter5.FiniteCoproductCocompletion
public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
public import HigherToposTheory.Chapter5.IdempotentCompletion

import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.SmallFilteredIdempotentCompleteness
import HigherToposTheory.Chapter5.SmallIdempotentCompletion

/-!
# Relative free cocompletions, presheaves, and idempotent completions

[HTT Definition 5.3.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=433),
[Example 5.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=433), and
[Example 5.3.6.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=433)
(April 9, 2017, printed p. 415).

- **Definition 5.3.6.5** (corrected per source erratum Hub `#3536` to read `𝒦`-indexed colimits
  rather than the printed misprint "limits"): given shape classes `𝒦, 𝒦'` in `SSet.{v}`,
  `IsRelativeFreeCocompletion 𝒦 𝒦' j` specializes `IsFreeCocompletion 𝒦' R j` to the collection
  `R = colimitDiagramsIndexedBy 𝒦 C` of all `𝒦`-indexed colimit diagrams in `C`. It states the
  defining universal property (conditions (1)–(2) of Proposition 5.3.6.2, determining `P` up to
  equivalence via Remark 5.3.6.3) for a given map `j : C ⟶ P` without assuming general existence
  (Proposition 5.3.6.2, proved as `exists_isFreeCocompletion`, not used here), without requiring
  condition (3) (full faithfulness of `j`), and without imposing `𝒦 ≤ 𝒦'`, `C.Quasicategory`, or
  `AdmitsColimitsIndexedBy 𝒦 C`;
  targets `D` range over quasicategories in `SSet.{v}`, so shapes in `𝒦'` should be small relative
  to `v`.
- **Example 5.3.6.6**: for `𝒦 = ⊥` and `𝒦' = smallShapes`, the Yoneda embedding exhibits
  `P(A)` as `P^{smallShapes}_⊥(A)`, uniquely up to equivalence.
- **Example 5.3.6.9**: for `𝒦 = ⊥` and `𝒦' = idemShape` (`{Idem}`), every `Idem`-indexed colimit
  is absolute (preserved by every functor between quasicategories), a quasicategory has
  `idemShape`-indexed colimits iff it is idempotent complete, every quasicategory `C : SSet.{v}`
  has a same-universe idempotent completion in `SSet.{v}`, and for every map `f : C ⟶ P` out of a
  quasicategory `C` in `SSet.{v}`:
  `IsRelativeFreeCocompletion ⊥ idemShape f ↔ IsFreeCocompletion idemShape ∅ f ↔ P.Quasicategory ∧ IsIdempotentCompletion f`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (Idem HasSimplicialHomotopyInverse
  fullyFaithfulSSetULift quasicategory_ulift_iff kanComplex_ulift_iff
  isIso_toKanHomotopyCategory_map_iff_of_kan toKanHomotopyCategory)
open scoped Simplicial

namespace HigherToposTheory

universe u v w

noncomputable section

/-! ### HTT Definition 5.3.6.5: relative free cocompletions -/

/-- **HTT Definition 5.3.6.5** (corrected per source erratum Hub `#3536`: colimits rather than the
printed misprint "limits"). States the defining universal property (conditions (1)–(2) of
Proposition 5.3.6.2, determining `P` up to equivalence via Remark 5.3.6.3) for a given map
`j : C ⟶ P` to freely adjoin `𝒦'`-indexed colimits while preserving all existing `𝒦`-indexed
colimits in `C`. General existence is Proposition 5.3.6.2, proved as `exists_isFreeCocompletion`,
not used here. Condition (3) (full faithfulness of `j`) is omitted from the predicate, and the
printed hypotheses `𝒦 ≤ 𝒦'`, `C.Quasicategory`, and `AdmitsColimitsIndexedBy 𝒦 C` are not
required. Test targets `D` range over quasicategories in `SSet.{v}`, so shapes in `𝒦'` should be
small relative to `v`. -/
@[expose] def IsRelativeFreeCocompletion (𝒦 𝒦' : ObjectProperty SSet.{v}) {C P : SSet.{v}}
    (j : C ⟶ P) : Prop :=
  IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C) j

/-- Any map satisfying `IsRelativeFreeCocompletion 𝒦 𝒦' j` preserves all `𝒦`-indexed colimits. -/
theorem IsRelativeFreeCocompletion.preservesColimits {𝒦 𝒦' : ObjectProperty SSet.{v}}
    {C P : SSet.{v}} {j : C ⟶ P} (h : IsRelativeFreeCocompletion 𝒦 𝒦' j) :
    PreservesColimitsIndexedBy 𝒦 j :=
  carriesToColimits_colimitDiagramsIndexedBy.1 h.carriesToColimits

/-- For the empty class of shapes `⊥`, there are no `⊥`-indexed colimit diagrams. -/
@[simp]
theorem colimitDiagramsIndexedBy_bot (C : SSet.{v}) :
    colimitDiagramsIndexedBy (⊥ : ObjectProperty SSet.{v}) C = ∅ := by
  ext ⟨K, p⟩
  simp only [colimitDiagramsIndexedBy, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hK, _⟩
  exact hK

/-- When `𝒦 = ⊥`, `IsRelativeFreeCocompletion ⊥ 𝒦' j` reduces to `IsFreeCocompletion 𝒦' ∅ j`. -/
theorem isRelativeFreeCocompletion_bot_iff {𝒦' : ObjectProperty SSet.{v}} {C P : SSet.{v}}
    (j : C ⟶ P) :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{v}) 𝒦' j ↔
      IsFreeCocompletion 𝒦' ∅ j := by
  rw [IsRelativeFreeCocompletion, colimitDiagramsIndexedBy_bot]

/-! ### HTT Example 5.3.6.6: presheaves as `P^{smallShapes}_⊥(A)` -/

/-- **HTT Example 5.3.6.6** (lifted presheaves in arbitrary ambient universe `max (u + 1) w`).
With `𝒦 = ⊥` and `𝒦' = smallShapes`, the Yoneda embedding exhibits `PresheafAmbient.presheaves A`
as `P^{smallShapes}_⊥(A)`. -/
theorem isRelativeFreeCocompletion_yoneda (A : SSet.{u}) :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{max (u + 1) w})
      smallShapes.{u, max (u + 1) w} (PresheafAmbient.yoneda.{u, w} A) :=
  (isRelativeFreeCocompletion_bot_iff _).2 (isFreeCocompletion_yoneda.{u, w} A)

/-- **HTT Example 5.3.6.6** (unlifted presheaves in `SSet.{u + 1}`). -/
theorem isRelativeFreeCocompletion_printedYonedaEmbedding (A : SSet.{u}) :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{u + 1})
      smallShapes.{u, u + 1} (printedYonedaEmbedding A) :=
  (isRelativeFreeCocompletion_bot_iff _).2 (isFreeCocompletion_printedYonedaEmbedding A)

/-- **HTT Example 5.3.6.6** (equivalence characterization in arbitrary ambient universe):
a map out of lifted `A` exhibits `P` as `P^{smallShapes}_⊥(A)` iff `P` is a quasicategory
equivalent to `PresheafAmbient.presheaves A` compatibly with the Yoneda embedding up to homotopy. -/
theorem isRelativeFreeCocompletion_bot_smallShapes_iff_exists_categoricalEquivalence (A : SSet.{u})
    {P : SSet.{max (u + 1) w}}
    (j : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ P) :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{max (u + 1) w})
        smallShapes.{u, max (u + 1) w} j ↔
      P.Quasicategory ∧ ∃ e : PresheafAmbient.presheaves.{u, w} A ⟶ P,
        categoricalEquivalences e ∧
        AreHomotopic (PresheafAmbient.yoneda.{u, w} A ≫ e) j := by
  constructor
  · intro hj
    let : P.Quasicategory := hj.quasicategory
    exact ⟨inferInstance,
      ((isRelativeFreeCocompletion_yoneda.{u, w} A).iff_exists_categoricalEquivalence j).1 hj⟩
  · rintro ⟨hP, he⟩
    let : P.Quasicategory := hP
    exact ((isRelativeFreeCocompletion_yoneda.{u, w} A).iff_exists_categoricalEquivalence j).2 he

/-- **HTT Example 5.3.6.6** (equivalence characterization in `SSet.{u + 1}`): a map
`j : (SSet.uliftFunctor.obj A) ⟶ P` exhibits `P` as `P^{smallShapes}_⊥(A)` iff `P` is a
quasicategory equivalent to `printedPresheaves A` compatibly with `printedYonedaEmbedding A`. -/
theorem isRelativeFreeCocompletion_bot_smallShapes_printed_iff_exists_categoricalEquivalence
    (A : SSet.{u}) {P : SSet.{u + 1}}
    (j : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ P) :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{u + 1}) smallShapes.{u, u + 1} j ↔
      P.Quasicategory ∧ ∃ e : printedPresheaves A ⟶ P,
        categoricalEquivalences e ∧
        AreHomotopic (printedYonedaEmbedding A ≫ e) j := by
  constructor
  · intro hj
    let : P.Quasicategory := hj.quasicategory
    exact ⟨inferInstance,
      ((isRelativeFreeCocompletion_printedYonedaEmbedding A).iff_exists_categoricalEquivalence j).1 hj⟩
  · rintro ⟨hP, he⟩
    let : P.Quasicategory := hP
    exact ((isRelativeFreeCocompletion_printedYonedaEmbedding A).iff_exists_categoricalEquivalence j).2 he

/-! ### HTT Example 5.3.6.9: idempotent completion as `P^{{Idem}}_⊥(C)` -/

/-- The singleton class of shapes consisting of the walking idempotent `Idem.{v}`. -/
@[expose] def idemShape : ObjectProperty SSet.{v} := fun K ↦ K = Idem.{v}

/-- Having `idemShape`-indexed colimits is equivalent to being idempotent complete
(HTT Corollary 4.4.5.15). -/
theorem admitsColimitsIndexedBy_idemShape_iff {C : SSet.{v}} [C.Quasicategory] :
    AdmitsColimitsIndexedBy idemShape.{v} C ↔ IsIdempotentComplete C := by
  constructor
  · intro h
    exact ((isIdempotentComplete_tfae (C := C)).out 2 1).1 (fun F ↦ h rfl F)
  · rintro h K rfl d
    have h' : ∀ F : Idempotent C,
        ∃ c, simplicialRightConeDiagram.app Idem.{v} ≫ c = F ∧ IsColimitDiagram c :=
      ((isIdempotentComplete_tfae (C := C)).out 1 2).1 h
    exact h' d

/-- Every `Idem`-indexed colimit cone in a quasicategory is absolute: every functor between
quasicategories preserves it (combining HTT Proposition 4.4.5.12 and Corollary 4.4.5.14). -/
theorem preservesColimitsIndexedBy_idemShape {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) : PreservesColimitsIndexedBy idemShape.{v} f := by
  rintro K rfl q hq
  let d : Idem.{v} ⟶ C := simplicialRightConeDiagram.app Idem.{v} ≫ q
  obtain ⟨G, hG⟩ := (idempotent_extends_iff_hasColimit d).2 ⟨q, rfl, hq⟩
  let q' : simplicialRightCone Idem.{v} ⟶ C := strongRetractionCone ≫ G
  have hq'_base : simplicialRightConeDiagram.app Idem.{v} ≫ q' = d := by
    change simplicialJoinInl Idem.{v} Δ[0] ≫ strongRetractionCone ≫ G = d
    rw [strongRetractionCone_inl_assoc, hG]
  have hq'_colim : IsColimitDiagram q' := isColimitDiagram_strongRetractionCone G
  have hq'f_colim : IsColimitDiagram (q' ≫ f) := by
    change IsColimitDiagram ((strongRetractionCone ≫ G) ≫ f)
    rw [Category.assoc]
    exact isColimitDiagram_strongRetractionCone (G ≫ f)
  let c₀ := (simplicialUndercategoryVertexEquiv d).symm ⟨q, rfl⟩
  let c₁ := (simplicialUndercategoryVertexEquiv d).symm ⟨q', hq'_base⟩
  have hc₀_val : (simplicialUndercategoryVertexEquiv d c₀).val = q :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hc₁_val : (simplicialUndercategoryVertexEquiv d c₁).val = q' :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let : (simplicialUndercategory (d ≫ f)).Quasicategory :=
    quasicategory_simplicialUndercategory (d ≫ f)
  have hc₀_init : SimplicialMap.IsHInitial c₀ :=
    (isInfinityColimit_iff_isHInitial d c₀).1
      ((isInfinityColimit_iff_isColimitDiagram d c₀).2 (hc₀_val.symm ▸ hq))
  have hc₁_init : SimplicialMap.IsHInitial c₁ :=
    (isInfinityColimit_iff_isHInitial d c₁).1
      ((isInfinityColimit_iff_isColimitDiagram d c₁).2 (hc₁_val.symm ▸ hq'_colim))
  obtain ⟨hInit₀⟩ := hc₀_init.isInitial_homotopyCategory
  obtain ⟨hInit₁⟩ := hc₁_init.isInitial_homotopyCategory
  let e : HomotopyCategory.mk c₀ ≅ HomotopyCategory.mk c₁ := hInit₀.uniqueUpToIso hInit₁
  let e' : HomotopyCategory.mk ((simplicialUndercategoryPostcomp d f).app (op ⦋0⦌) c₀) ≅
      HomotopyCategory.mk ((simplicialUndercategoryPostcomp d f).app (op ⦋0⦌) c₁) :=
    (SSet.mapHomotopyCategory (simplicialUndercategoryPostcomp d f)).mapIso e
  have hpost (u : (simplicialUndercategory d) _⦋0⦌) :
      (simplicialUndercategoryVertexEquiv (d ≫ f)
        ((simplicialUndercategoryPostcomp d f).app (op ⦋0⦌) u)).val =
        (simplicialUndercategoryVertexEquiv d u).val ≫ f := by
    have hy : SSet.yonedaEquiv.symm ((simplicialUndercategoryPostcomp d f).app (op ⦋0⦌) u) =
        SSet.yonedaEquiv.symm u ≫ simplicialUndercategoryPostcomp d f := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
      ← simplicialUndercategoryVertexEquiv_apply_val]
  have hc₁'_init : SimplicialMap.IsHInitial
      ((simplicialUndercategoryPostcomp d f).app (op ⦋0⦌) c₁) := by
    apply (isInfinityColimit_iff_isHInitial (d ≫ f) _).1
    rw [isInfinityColimit_iff_isColimitDiagram, hpost, hc₁_val]
    exact hq'f_colim
  have hc₀'_init : SimplicialMap.IsHInitial
      ((simplicialUndercategoryPostcomp d f).app (op ⦋0⦌) c₀) :=
    (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e').2 hc₁'_init
  have hfin := (isInfinityColimit_iff_isColimitDiagram (d ≫ f) _).1
    ((isInfinityColimit_iff_isHInitial (d ≫ f) _).2 hc₀'_init)
  rwa [hpost, hc₀_val] at hfin

/-- Every functor between quasicategories preserves `idemShape`-indexed colimits, so
`functorsPreservingColimits idemShape C D` is the entire functor quasicategory. -/
theorem functorsPreservingColimits_idemShape (C D : SSet.{v}) [C.Quasicategory] [D.Quasicategory] :
    functorsPreservingColimits idemShape.{v} C D = ⊤ := by
  apply le_antisymm le_top
  intro d x _
  exact (mem_fullSubcategory_obj _ _).2 fun _ ↦ preservesColimitsIndexedBy_idemShape _

/-! ### Invariance and same-universe existence of idempotent completions -/

private theorem isFullyFaithful_comp_of_quasicategories {A B C : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ C}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap] at hf hg ⊢
  intro x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace ((f ≫ g).app (op ⦋0⦌) x) ((f ≫ g).app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x))
      (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have hEq : rightMappingSpaceMap (f ≫ g) x y =
      rightMappingSpaceMap f x y ≫
        rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    have hL : (rightMappingSpaceHomEquiv _ _ _ (rightMappingSpaceMap (f ≫ g) x y)).val =
        (rightMappingSpaceHomEquiv _ x y (𝟙 _)).val ≫ (f ≫ g) := by
      rw [← Category.id_comp (rightMappingSpaceMap (f ≫ g) x y), rightMappingSpaceMap_homEquiv]
    have hR : (rightMappingSpaceHomEquiv _ _ _
        (rightMappingSpaceMap f x y ≫
          rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).val =
        ((rightMappingSpaceHomEquiv _ x y (𝟙 _)).val ≫ f) ≫ g := by
      rw [rightMappingSpaceMap_homEquiv, ← Category.id_comp (rightMappingSpaceMap f x y),
        rightMappingSpaceMap_homEquiv]
    exact hL.trans ((Category.assoc _ _ _).symm.trans hR.symm)
  rw [hEq]
  let : IsIso (toKanHomotopyCategory.map (rightMappingSpaceMap f x y)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (hf x y)
  let : IsIso (toKanHomotopyCategory.map
      (rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (hg (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [Functor.map_comp]
  infer_instance

private theorem isIdempotentComplete_of_categoricalEquivalences {D E : SSet.{v}}
    [D.Quasicategory] [E.Quasicategory] {e : D ⟶ E} (he : categoricalEquivalences e)
    (hD : IsIdempotentComplete D) : IsIdempotentComplete E :=
  admitsColimitsIndexedBy_idemShape_iff.1
    ((admitsColimitsIndexedBy_idemShape_iff.2 hD).of_categoricalEquivalences he)

/-- Postcomposing an idempotent completion with a categorical equivalence preserves
`IsIdempotentCompletion`. -/
theorem IsIdempotentCompletion.comp_categoricalEquivalences {C D E : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {f : C ⟶ D} (hf : IsIdempotentCompletion f) {e : D ⟶ E} (he : categoricalEquivalences e) :
    IsIdempotentCompletion (f ≫ e) where
  isFullyFaithful := isFullyFaithful_comp_of_quasicategories hf.isFullyFaithful
    ((SimplicialMap.isGeometricEquivalence_iff e).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)).1
  isIdempotentComplete := isIdempotentComplete_of_categoricalEquivalences he hf.isIdempotentComplete
  retractDense y := by
    have hEss : (SSet.mapHomotopyCategory e).EssSurj :=
      ((SimplicialMap.isGeometricEquivalence_iff e).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)).2
    obtain ⟨dObj, ⟨i⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk y)
    obtain ⟨d, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective dObj
    obtain ⟨x, ⟨r⟩⟩ := hf.retractDense d
    let r' : Retract ((SSet.mapHomotopyCategory e).obj (HomotopyCategory.mk d))
        ((SSet.mapHomotopyCategory e).obj (HomotopyCategory.mk (f.app (op ⦋0⦌) x))) :=
      r.map (SSet.mapHomotopyCategory e)
    let jL : (SSet.mapHomotopyCategory e).obj (HomotopyCategory.objEquiv.symm d) ≅
        (SSet.mapHomotopyCategory e).obj (HomotopyCategory.mk d) :=
      eqToIso rfl
    let jR : (SSet.mapHomotopyCategory e).obj (HomotopyCategory.mk (f.app (op ⦋0⦌) x)) ≅
        HomotopyCategory.mk ((f ≫ e).app (op ⦋0⦌) x) :=
      eqToIso rfl
    refine ⟨x, ⟨?_⟩⟩
    exact {
      i := i.inv ≫ jL.hom ≫ r'.i ≫ jR.hom
      r := jR.inv ≫ r'.r ≫ jL.inv ≫ i.hom
      retract := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, r'.retract_assoc, Iso.inv_hom_id] }

private def pointIhomIso (C : SSet.{v}) : (ihom (Δ[0] : SSet.{v})).obj C ≅ C :=
  Yoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun T ↦
      (((ihom.adjunction (Δ[0] : SSet.{v})).homEquiv T.unop C).symm.trans
        (Equiv.ofBijective
          (fun g ↦ CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from T.unop) (𝟙 T.unop) ≫ g)
          ⟨fun g₁ g₂ h ↦ by
            have hEq : CartesianMonoidalCategory.snd (Δ[0] : SSet.{v}) T.unop ≫
                CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from T.unop) (𝟙 T.unop) = 𝟙 _ := by
              apply CartesianMonoidalCategory.hom_ext
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _
              · simp
            simpa [← Category.assoc, hEq] using
              congrArg (CartesianMonoidalCategory.snd (Δ[0] : SSet.{v}) T.unop ≫ ·) h,
           fun h ↦ ⟨CartesianMonoidalCategory.snd (Δ[0] : SSet.{v}) T.unop ≫ h,
             by simp [← Category.assoc]⟩⟩)).toIso)
      (fun {T U} α ↦ by
        ext g
        change CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from U.unop) (𝟙 U.unop) ≫
          uncurry (α.unop ≫ g) =
          α.unop ≫ CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from T.unop) (𝟙 T.unop) ≫
            uncurry g
        rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
        congr 1))

private theorem coherentIso_endpoint_categoricalEquivalence (x : SSet.coherentIso.{v} _⦋0⦌) :
    SSet.categoricalEquivalences (SSet.const x : (Δ[0] : SSet.{v}) ⟶ SSet.coherentIso.{v}) := by
  let eT := terminalIsoIsTerminal (stdSimplex.isTerminalObj₀.{v})
  have hTerm : SSet.categoricalEquivalences
      (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{v}) := by
    have hEq : terminal.from SSet.coherentIso.{v} ≫ eT.hom =
        stdSimplex.isTerminalObj₀.from SSet.coherentIso.{v} :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hEq]
    exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalence_of_rlp_monomorphisms SSet.coherentIso.rlp_terminal_from)
      (SSet.categoricalEquivalences.of_isIso _)
  have hComp : SSet.const x ≫ stdSimplex.isTerminalObj₀.from SSet.coherentIso.{v} =
      𝟙 (Δ[0] : SSet.{v}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hId : SSet.categoricalEquivalences (𝟙 (Δ[0] : SSet.{v})) :=
    SSet.categoricalEquivalences.id_mem _
  rw [← hComp] at hId
  exact SSet.categoricalEquivalences.of_postcomp _ _ hTerm hId

private theorem vertex_iso_of_areHomotopic {K C : SSet.{v}} [C.Quasicategory] {f g : K ⟶ C}
    (h : AreHomotopic f g) (x : K _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) x)) := by
  obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso f g).1 h
  have he := (mapHomotopyCategory (evalAtVertex x C)).mapIso e
  have h1 : (mapHomotopyCategory (evalAtVertex x C)).obj
      (HomotopyCategory.mk (functionSpaceVertexEquiv K C f)) =
      HomotopyCategory.mk (f.app (op ⦋0⦌) x) :=
    congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv f x)
  have h2 : (mapHomotopyCategory (evalAtVertex x C)).obj
      (HomotopyCategory.mk (functionSpaceVertexEquiv K C g)) =
      HomotopyCategory.mk (g.app (op ⦋0⦌) x) :=
    congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv g x)
  exact ⟨eqToIso h1.symm ≪≫ he ≪≫ eqToIso h2⟩

/-- `IsIdempotentCompletion` is invariant under homotopy of functors. -/
theorem IsIdempotentCompletion.of_areHomotopic {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory]
    {f g : C ⟶ D} (h : AreHomotopic f g) (hf : IsIdempotentCompletion f) :
    IsIdempotentCompletion g where
  isFullyFaithful := by
    obtain ⟨H, h₀, h₁⟩ :=
      LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq
        ((areHomotopic_iff_functionSpaceIsoClass_eq f g).1 h)
    let J : SSet.{v} := SSet.coherentIso.{v}
    let H' : C ⟶ (ihom J).obj D := curry ((β_ J C).hom ≫ H)
    let ev (x : J _⦋0⦌) : (ihom J).obj D ⟶ D :=
      (pre (SSet.const x : (Δ[0] : SSet.{v}) ⟶ J)).app D ≫ (pointIhomIso D).hom
    have hEvEq (x : J _⦋0⦌) : H' ≫ ev x = CartesianMonoidalCategory.lift (𝟙 C) (SSet.const x) ≫ H := by
      change curry ((β_ J C).hom ≫ H) ≫
        (pre (SSet.const x : (Δ[0] : SSet.{v}) ⟶ J)).app D ≫ (pointIhomIso D).hom = _
      rw [← Category.assoc]
      dsimp only [pointIhomIso]
      change CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from C) (𝟙 C) ≫
        uncurry (curry ((β_ J C).hom ≫ H) ≫
          (pre (SSet.const x : (Δ[0] : SSet.{v}) ⟶ J)).app D) = _
      rw [uncurry_pre_app, uncurry_curry, ← Category.assoc, ← Category.assoc]
      congr 1
    have hEvCat (x : J _⦋0⦌) : SSet.categoricalEquivalences (ev x) :=
      SSet.categoricalEquivalences.comp_mem _ _
        ((SSet.categoricalEquivalences_iff_pre (SSet.const x)).1
          (coherentIso_endpoint_categoricalEquivalence x) D)
        (SSet.categoricalEquivalences.of_isIso _)
    have e0 : H' ≫ ev SSet.coherentIso.x₀ = f := (hEvEq SSet.coherentIso.x₀).trans h₀
    have e1 : H' ≫ ev SSet.coherentIso.x₁ = g := (hEvEq SSet.coherentIso.x₁).trans h₁
    let : ((ihom J).obj D).Quasicategory := functorSimplicialSet_quasicategory J D
    have h0 := (SimplicialMap.postcomp_geometricEquivalence_iff H' (ev SSet.coherentIso.x₀)
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (hEvCat _))).1
    have h1 := (SimplicialMap.postcomp_geometricEquivalence_iff H' (ev SSet.coherentIso.x₁)
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (hEvCat _))).1
    exact e1 ▸ h1.2 (h0.1 (e0.symm ▸ hf.isFullyFaithful))
  isIdempotentComplete := hf.isIdempotentComplete
  retractDense y := by
    obtain ⟨x, ⟨r⟩⟩ := hf.retractDense y
    obtain ⟨i⟩ := vertex_iso_of_areHomotopic h x
    refine ⟨x, ⟨?_⟩⟩
    exact {
      i := r.i ≫ i.hom
      r := i.inv ≫ r.r
      retract := by simp only [Category.assoc, Iso.hom_inv_id_assoc, r.retract] }

/-! ### Same-universe idempotent completion (HTT 5.1.4.2 + 5.1.4.10) -/

private abbrev liftV {C : SSet.{v}} (x : C _⦋0⦌) :
    (SSet.uliftFunctor.{v + 1, v}).obj C _⦋0⦌ :=
  ULift.up x

private theorem lift_const_any {A B : SSet.{v}} (x : B _⦋0⦌) :
    (SSet.uliftFunctor.{v + 1, v}).map (SSet.const x : A ⟶ B) = SSet.const (liftV x) := by
  ext d _; rfl

set_option backward.isDefEq.respectTransparency false in
private def uliftRightMappingHom {C : SSet.{v}} (x y : C _⦋0⦌) :
    (SSet.uliftFunctor.{v + 1, v}).obj (rightMappingSpace x y) ⟶
      rightMappingSpace (C := (SSet.uliftFunctor.{v + 1, v}).obj C) (liftV x) (liftV y) :=
  let c₀ : simplicialRightCone (rightMappingSpace x y) ⟶ C :=
    (rightMappingSpaceHomEquiv _ x y (𝟙 _)).val
  (rightMappingSpaceHomEquiv ((SSet.uliftFunctor.{v + 1, v}).obj (rightMappingSpace x y))
    (liftV x) (liftV y)).symm
    ⟨IndAmbient.liftCone.{v, v + 1} c₀,
      by
        change simplicialRightConeDiagram.app _ ≫ IndAmbient.liftCone.{v, v + 1} c₀ = _
        rw [IndAmbient.liftCone_diagram]
        change (SSet.uliftFunctor.{v + 1, v}).map (simplicialJoinInl _ _ ≫
          (rightMappingSpaceHomEquiv _ x y (𝟙 _)).val) = _
        rw [(rightMappingSpaceHomEquiv _ x y (𝟙 _)).property.1, lift_const_any],
      by
        have hpt := IndAmbient.liftCone_point.{v, v + 1} c₀
        exact hpt.trans (by
          change _ ≫ (SSet.uliftFunctor.{v + 1, v}).map (simplicialJoinInr _ _ ≫
            (rightMappingSpaceHomEquiv _ x y (𝟙 _)).val) = _
          rw [(rightMappingSpaceHomEquiv _ x y (𝟙 _)).property.2, IndAmbient.lift_const])⟩

set_option backward.isDefEq.respectTransparency false in
private theorem uliftRightMappingHom_homEquiv {C T : SSet.{v}} (x y : C _⦋0⦌)
    (g : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceHomEquiv (X := (SSet.uliftFunctor.{v + 1, v}).obj C)
      ((SSet.uliftFunctor.{v + 1, v}).obj T) (liftV x) (liftV y)
      ((SSet.uliftFunctor.{v + 1, v}).map g ≫ uliftRightMappingHom x y)).val =
      IndAmbient.liftCone.{v, v + 1} (K := T) (rightMappingSpaceHomEquiv T x y g).val := by
  rw [rightMappingSpaceHomEquiv_naturality, uliftRightMappingHom, Equiv.apply_symm_apply]
  let c₀ : simplicialRightCone (rightMappingSpace x y) ⟶ C :=
    (rightMappingSpaceHomEquiv _ x y (𝟙 _)).val
  have hnat := IndAmbient.liftCone_naturality.{v, v + 1} g c₀
  have h := rightMappingSpaceHomEquiv_naturality x y g (𝟙 (rightMappingSpace x y))
  rw [Category.comp_id] at h
  exact hnat.trans (congrArg (IndAmbient.liftCone.{v, v + 1} (K := T)) h.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_uliftRightMappingHom {C : SSet.{v}} (x y : C _⦋0⦌) :
    IsIso (uliftRightMappingHom x y) := by
  let F := SSet.uliftFunctor.{v + 1, v}
  let ff := fullyFaithfulSSetULift.{v, v + 1}
  have hBij (T : SSet.{v}) : Function.Bijective
      (fun g : T ⟶ rightMappingSpace x y ↦ F.map g ≫ uliftRightMappingHom x y) := by
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ h
      have hVal := congrArg (fun m ↦ (rightMappingSpaceHomEquiv (X := F.obj C) (F.obj T)
        (liftV x) (liftV y) m).val) h
      have h1 := uliftRightMappingHom_homEquiv x y g₁
      have h2 := uliftRightMappingHom_homEquiv x y g₂
      have hLift : IndAmbient.liftCone.{v, v + 1} (K := T) (rightMappingSpaceHomEquiv T x y g₁).val =
          IndAmbient.liftCone.{v, v + 1} (K := T) (rightMappingSpaceHomEquiv T x y g₂).val :=
        h1.symm.trans (hVal.trans h2)
      apply (rightMappingSpaceHomEquiv T x y).injective
      apply Subtype.ext
      apply ff.map_injective
      exact (cancel_epi (LeanFormalizations.Quasicategories.uliftJoinStdIso.{v, v + 1} T ⦋0⦌).inv).1 hLift
    · intro k
      let a := rightMappingSpaceHomEquiv (X := F.obj C) (F.obj T) (liftV x) (liftV y) k
      let a₀ : simplicialRightCone T ⟶ C := IndAmbient.descendCone.{v, v + 1} (J := T) a.val
      have ha₀_inl : simplicialJoinInl T Δ[0] ≫ a₀ = SSet.const x := by
        apply ff.map_injective
        have h1 := IndAmbient.liftCone_diagram.{v, v + 1} (K := T) a₀
        rw [IndAmbient.liftCone_descendCone] at h1
        exact h1.symm.trans (a.property.1.trans (lift_const_any x).symm)
      have ha₀_inr : simplicialJoinInr T Δ[0] ≫ a₀ = SSet.const y := by
        apply ff.map_injective
        apply (cancel_epi (LeanFormalizations.Quasicategories.uliftStdIso.{v, v + 1} ⦋0⦌).inv).1
        have h2 := IndAmbient.liftCone_point.{v, v + 1} (K := T) a₀
        rw [IndAmbient.liftCone_descendCone] at h2
        rw [← h2, IndAmbient.lift_const]
        exact a.property.2
      let g := (rightMappingSpaceHomEquiv T x y).symm ⟨a₀, ha₀_inl, ha₀_inr⟩
      refine ⟨g, (rightMappingSpaceHomEquiv (X := F.obj C) (F.obj T) (liftV x) (liftV y)).injective
        (Subtype.ext ?_)⟩
      rw [uliftRightMappingHom_homEquiv]
      dsimp only [g]
      rw [Equiv.apply_symm_apply]
      exact IndAmbient.liftCone_descendCone a.val
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  let e := LeanFormalizations.Quasicategories.uliftStdIso.{v, v + 1} d.unop
  let m := uliftRightMappingHom x y
  let L : (SSet.stdSimplex.obj d.unop ⟶ F.obj (rightMappingSpace x y)) ≃
      (SSet.stdSimplex.obj d.unop ⟶ rightMappingSpace x y) :=
    (Iso.homCongr e (Iso.refl _)).symm.trans ff.homEquiv.symm
  let R : (F.obj (SSet.stdSimplex.obj d.unop) ⟶
      rightMappingSpace (C := F.obj C) (liftV x) (liftV y)) ≃
      (SSet.stdSimplex.obj d.unop ⟶
      rightMappingSpace (C := F.obj C) (liftV x) (liftV y)) :=
    Iso.homCongr e (Iso.refl _)
  let E : (F.obj (rightMappingSpace x y)).obj d ≃
      (SSet.stdSimplex.obj d.unop ⟶ rightMappingSpace x y) :=
    SSet.yonedaEquiv.symm.trans L
  have h : (fun a : (F.obj (rightMappingSpace x y)).obj d ↦ m.app d a) =
      fun a ↦ SSet.yonedaEquiv (R (F.map (E a) ≫ m)) := funext fun a ↦ by
    have hEa : e.inv ≫ F.map (E a) = SSet.yonedaEquiv.symm a := by
      change e.inv ≫ F.map (ff.preimage (e.hom ≫ SSet.yonedaEquiv.symm a ≫ 𝟙 _)) = _
      rw [ff.map_preimage, Category.comp_id, Iso.inv_hom_id_assoc]
    have hR : R (F.map (E a) ≫ m) = SSet.yonedaEquiv.symm a ≫ m := by
      change e.inv ≫ (F.map (E a) ≫ m) ≫ 𝟙 _ = _
      rw [Category.comp_id, ← Category.assoc, hEa]
    rw [hR, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change Function.Bijective (fun a ↦ m.app d a)
  rw [h]
  exact SSet.yonedaEquiv.bijective.comp (R.bijective.comp ((hBij _).comp E.bijective))

private def uliftRightMappingIso {C : SSet.{v}} (x y : C _⦋0⦌) :
    (SSet.uliftFunctor.{v + 1, v}).obj (rightMappingSpace x y) ≅
      rightMappingSpace (C := (SSet.uliftFunctor.{v + 1, v}).obj C) (liftV x) (liftV y) :=
  letI := isIso_uliftRightMappingHom x y
  asIso (uliftRightMappingHom x y)

set_option backward.isDefEq.respectTransparency false in
private theorem uliftRightMappingIso_naturality {C D : SSet.{v}} (f : C ⟶ D) (x y : C _⦋0⦌) :
    (SSet.uliftFunctor.{v + 1, v}).map (rightMappingSpaceMap f x y) ≫
        (uliftRightMappingIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
      (uliftRightMappingIso x y).hom ≫
        rightMappingSpaceMap ((SSet.uliftFunctor.{v + 1, v}).map f) (liftV x) (liftV y) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  apply (rightMappingSpaceHomEquiv (X := L.obj D) (L.obj (rightMappingSpace x y))
    (liftV (f.app (op ⦋0⦌) x)) (liftV (f.app (op ⦋0⦌) y))).injective
  apply Subtype.ext
  have hL : (rightMappingSpaceHomEquiv (X := L.obj D) (L.obj (rightMappingSpace x y))
      (liftV (f.app (op ⦋0⦌) x)) (liftV (f.app (op ⦋0⦌) y))
      (L.map (rightMappingSpaceMap f x y) ≫
        (uliftRightMappingIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom)).val =
      IndAmbient.liftCone.{v, v + 1} (K := rightMappingSpace x y)
        ((rightMappingSpaceHomEquiv _ x y (𝟙 _)).val ≫ f) := by
    change (rightMappingSpaceHomEquiv (X := L.obj D) _ _ _ (L.map (rightMappingSpaceMap f x y) ≫
      uliftRightMappingHom (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).val = _
    rw [uliftRightMappingHom_homEquiv]
    congr 1
    rw [← Category.id_comp (rightMappingSpaceMap f x y), rightMappingSpaceMap_homEquiv]
  have hR : (rightMappingSpaceHomEquiv (X := L.obj D) (L.obj (rightMappingSpace x y))
      (liftV (f.app (op ⦋0⦌) x)) (liftV (f.app (op ⦋0⦌) y))
      ((uliftRightMappingIso x y).hom ≫
        rightMappingSpaceMap (L.map f) (liftV x) (liftV y))).val =
      IndAmbient.liftCone.{v, v + 1} (K := rightMappingSpace x y)
        ((rightMappingSpaceHomEquiv _ x y (𝟙 _)).val ≫ f) := by
    change (rightMappingSpaceHomEquiv (X := L.obj D) _ _ _ (uliftRightMappingHom x y ≫
      rightMappingSpaceMap (L.map f) (liftV x) (liftV y))).val = _
    rw [rightMappingSpaceMap_homEquiv, uliftRightMappingHom, Equiv.apply_symm_apply]
    unfold IndAmbient.liftCone
    rw [Category.assoc, Functor.map_comp]
  exact hL.trans hR.symm

private theorem hasSimplicialHomotopyInverse_of_ulift {A B : SSet.{v}} (f : A ⟶ B)
    (hf : HasSimplicialHomotopyInverse ((SSet.uliftFunctor.{v + 1, v}).map f)) :
    HasSimplicialHomotopyInverse f := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let ff := fullyFaithfulSSetULift.{v, v + 1}
  obtain ⟨g', ⟨hL'⟩, ⟨hR'⟩⟩ := hf
  let g : B ⟶ A := ff.preimage g'
  have hg : L.map g = g' := ff.map_preimage g'
  have descHomotopy {X Y : SSet.{v}} {p q : X ⟶ Y}
      (H : SSet.Homotopy (L.map p) (L.map q)) : Nonempty (SSet.Homotopy p q) := by
    let eCyl : L.obj (X ⊗ (Δ[1] : SSet.{v})) ≅ L.obj X ⊗ (Δ[1] : SSet.{v + 1}) :=
      NatIso.ofComponents (fun _ ↦ Equiv.toIso
        { toFun := fun z ↦ (ULift.up z.down.1, ULift.up z.down.2.down)
          invFun := fun z ↦ ULift.up (z.1.down, ULift.up z.2.down)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
        (by intros; rfl)
    refine ⟨{
      h := ff.preimage (eCyl.hom ≫ H.h)
      h₀ := by
        apply ff.map_injective
        rw [Functor.map_comp, ff.map_preimage, ← Category.assoc]
        have hι0 : L.map (SSet.ι₀ (X := X)) ≫ eCyl.hom = SSet.ι₀ (X := L.obj X) := by
          ext d z
          · rfl
          · rfl
        rw [hι0]
        exact H.h₀
      h₁ := by
        apply ff.map_injective
        rw [Functor.map_comp, ff.map_preimage, ← Category.assoc]
        have hι1 : L.map (SSet.ι₁ (X := X)) ≫ eCyl.hom = SSet.ι₁ (X := L.obj X) := by
          ext d z
          · rfl
          · rfl
        rw [hι1]
        exact H.h₁
      rel := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨x, _⟩
        exact x.property.elim }⟩
  refine ⟨g, descHomotopy ?_, descHomotopy ?_⟩
  · rw [L.map_comp, L.map_id, hg]
    exact hL'
  · rw [L.map_comp, L.map_id, hg]
    exact hR'

set_option backward.isDefEq.respectTransparency false in
/-- Reflecting `IsIdempotentCompletion` down along `SSet.uliftFunctor.{v + 1, v}`. -/
private theorem isIdempotentCompletion_of_ulift {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : IsIdempotentCompletion ((SSet.uliftFunctor.{v + 1, v}).map f)) :
    IsIdempotentCompletion f where
  isFullyFaithful := by
    let L := SSet.uliftFunctor.{v + 1, v}
    let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
    let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap]
    intro x y
    have hL := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
      (L.map f)).1 hf.isFullyFaithful (liftV x) (liftV y)
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    let : (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (L.obj (rightMappingSpace x y)).KanComplex := (kanComplex_ulift_iff _).2 inferInstance
    let : (L.obj (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).KanComplex :=
      (kanComplex_ulift_iff _).2 inferInstance
    let : (rightMappingSpace (C := L.obj C) (liftV x) (liftV y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace (C := L.obj D) ((L.map f).app (op ⦋0⦌) (liftV x))
        ((L.map f).app (op ⦋0⦌) (liftV y))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let e₁ := uliftRightMappingIso x y
    let e₂ := uliftRightMappingIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
    have hnat : L.map (rightMappingSpaceMap f x y) =
        e₁.hom ≫ rightMappingSpaceMap (L.map f) (liftV x) (liftV y) ≫ e₂.inv := by
      have h := uliftRightMappingIso_naturality f x y
      rw [← Category.assoc, ← h, Category.assoc, e₂.hom_inv_id, Category.comp_id]
    have hMap : HasSimplicialHomotopyInverse (L.map (rightMappingSpaceMap f x y)) := by
      rw [hnat]
      let : IsIso (toKanHomotopyCategory.map
          (rightMappingSpaceMap (L.map f) (liftV x) (liftV y))) :=
        (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hL
      apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      rw [Functor.map_comp, Functor.map_comp]
      infer_instance
    exact hasSimplicialHomotopyInverse_of_ulift (rightMappingSpaceMap f x y) hMap
  isIdempotentComplete := by
    let L := SSet.uliftFunctor.{v + 1, v}
    let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
    apply ((isIdempotentComplete_tfae (C := D)).out 2 1).1
    intro F
    let e := liftedIdemIso.{v + 1, v}
    have hLD : ∀ G : Idempotent (L.obj D),
        ∃ c, simplicialRightConeDiagram.app Idem.{v + 1} ≫ c = G ∧ IsColimitDiagram c :=
      ((isIdempotentComplete_tfae (C := L.obj D)).out 1 2).1 hf.isIdempotentComplete
    obtain ⟨c, hc, hcol⟩ := hLD (e.inv ≫ L.map F)
    let c' : simplicialRightCone Idem.{v} ⟶ D :=
      IndAmbient.descendCone.{v, v + 1} (simplicialRightConeFunctor.map e.hom ≫ c)
    refine ⟨c', ?_, ?_⟩
    · apply fullyFaithfulSSetULift.{v, v + 1}.map_injective
      have h1 := congrArg (simplicialRightConeDiagram.app _ ≫ ·)
        (IndAmbient.liftCone_descendCone.{v, v + 1} (simplicialRightConeFunctor.map e.hom ≫ c))
      rw [IndAmbient.liftCone_diagram] at h1
      rw [h1, ← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
        Category.assoc, hc, e.hom_inv_id_assoc]
    · apply (IndAmbient.isColimitDiagram_liftCone_iff.{v, v + 1} c').1
      rw [IndAmbient.liftCone_descendCone]
      exact ((isCofinal_of_isIso e.hom).isColimitDiagram_reindex_iff c).2 hcol
  retractDense y := by
    let L := SSet.uliftFunctor.{v + 1, v}
    obtain ⟨x, ⟨r⟩⟩ := hf.retractDense (liftV y)
    refine ⟨x.down, ⟨?_⟩⟩
    exact r.map (homotopyCategoryULiftDown.{v + 1} D)

/-- **Same-universe existence of idempotent completions** (combining HTT Proposition 5.1.4.2 and
Remark 5.1.4.10): every quasicategory `C : SSet.{v}` has an idempotent completion `f : C ⟶ D`
within the same universe `v`. -/
theorem exists_sameUniverse_idempotentCompletion (C : SSet.{v}) [C.Quasicategory] :
    ∃ (D : SSet.{v}) (_ : D.Quasicategory) (f : C ⟶ D), IsIdempotentCompletion f := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let ff := fullyFaithfulSSetULift.{v, v + 1}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have hj := printedYonedaToIdempotentCompletion_isIdempotentCompletion C
  have hEss := (IsIdempotentCompletion.locallySmall_and_essentiallySmall C hj).2
  obtain ⟨K, hsK, hKq, l, hl⟩ := hEss
  let : FunctorToTypes.Small.{v} K := hsK
  let : K.Quasicategory := hKq
  let D : SSet.{v} := FunctorToTypes.shrink.{v} K
  let eK : L.obj D ≅ K := IndAmbient.shrinkLiftIso.{v, v + 1} K
  let : InnerFibration eK.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso eK.hom)
  let : (L.obj D).Quasicategory := quasicategory_of_innerFibration eK.hom
  let : D.Quasicategory := (quasicategory_ulift_iff D).1 inferInstance
  obtain ⟨lInv, hl₁, hl₂⟩ := (categoricalEquivalences_iff_exists_inverse l).1 hl
  have hlInv : categoricalEquivalences lInv :=
    (categoricalEquivalences_iff_exists_inverse lInv).2 ⟨l, hl₂, hl₁⟩
  let g : L.obj C ⟶ L.obj D := printedYonedaToIdempotentCompletion C ≫ lInv ≫ eK.inv
  have hg : IsIdempotentCompletion g :=
    hj.comp_categoricalEquivalences
      (categoricalEquivalences.comp_mem _ _ hlInv (categoricalEquivalences.of_isIso eK.inv))
  let f : C ⟶ D := ff.preimage g
  have hf_map : L.map f = g := ff.map_preimage g
  exact ⟨D, inferInstance, f, isIdempotentCompletion_of_ulift (hf_map.symm ▸ hg)⟩

/-- **HTT Example 5.3.6.9 (`⇐`)**: every idempotent completion `f : C ⟶ P` between quasicategories
exhibits `P` as `P^{{Idem}}_∅(C)`. -/
theorem IsIdempotentCompletion.isFreeCocompletion_idemShape {C P : SSet.{v}}
    [C.Quasicategory] [P.Quasicategory] {f : C ⟶ P} (hf : IsIdempotentCompletion f) :
    IsFreeCocompletion idemShape.{v} ∅ f := by
  refine IsFreeCocompletion.empty_iff.2 ⟨inferInstance,
    admitsColimitsIndexedBy_idemShape_iff.2 hf.isIdempotentComplete, fun D _ hD ↦ ?_⟩
  have hD' : IsIdempotentComplete D := admitsColimitsIndexedBy_idemShape_iff.1 hD
  have htop : functorsPreservingColimits idemShape.{v} P D = ⊤ :=
    functorsPreservingColimits_idemShape P D
  have hι : IsIso (functorsPreservingColimits idemShape.{v} P D).ι := by
    rw [htop]
    exact (Subcomplex.topIso _).isIso_hom
  have hpre : categoricalEquivalences ((pre f).app D) :=
    (isCategoricalEquivalence_pre_idempotentCompletion f hf.isFullyFaithful
      hf.isIdempotentComplete hD' hf.retractDense).categoricalEquivalences
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hpre

/-- **HTT Example 5.3.6.9** (full characterization in a single universe `v`): for any quasicategory
`C : SSet.{v}` and any map `f : C ⟶ P`, `f` freely adjoins `Idem`-indexed colimits iff `P` is a
quasicategory and `f` exhibits `P` as an idempotent completion of `C`. -/
theorem isFreeCocompletion_idemShape_iff_isIdempotentCompletion {C P : SSet.{v}}
    [C.Quasicategory] (f : C ⟶ P) :
    IsFreeCocompletion idemShape.{v} ∅ f ↔ P.Quasicategory ∧ IsIdempotentCompletion f := by
  constructor
  · intro hf
    let : P.Quasicategory := hf.quasicategory
    obtain ⟨D, hDq, f₀, hf₀⟩ := exists_sameUniverse_idempotentCompletion C
    let : D.Quasicategory := hDq
    have hf₀_free : IsFreeCocompletion idemShape.{v} ∅ f₀ := hf₀.isFreeCocompletion_idemShape
    obtain ⟨e, he, hhom⟩ := (hf₀_free.iff_exists_categoricalEquivalence f).1 hf
    exact ⟨inferInstance, (hf₀.comp_categoricalEquivalences he).of_areHomotopic hhom⟩
  · rintro ⟨hP, hf⟩
    let : P.Quasicategory := hP
    exact hf.isFreeCocompletion_idemShape

/-- **HTT Example 5.3.6.9** in the relative notation `P^{{Idem}}_⊥(C)` of Definition 5.3.6.5. -/
theorem isRelativeFreeCocompletion_bot_idemShape_iff_isIdempotentCompletion {C P : SSet.{v}}
    [C.Quasicategory] (f : C ⟶ P) :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{v}) idemShape.{v} f ↔
      P.Quasicategory ∧ IsIdempotentCompletion f :=
  (isRelativeFreeCocompletion_bot_iff f).trans
    (isFreeCocompletion_idemShape_iff_isIdempotentCompletion f)

/-- **HTT Example 5.3.6.9** (existence of `P^{{Idem}}_⊥(C)` in the same universe `v`). -/
theorem exists_isRelativeFreeCocompletion_bot_idemShape (C : SSet.{v}) [C.Quasicategory] :
    ∃ (P : SSet.{v}) (f : C ⟶ P),
      IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{v}) idemShape.{v} f ∧
      IsIdempotentCompletion f := by
  obtain ⟨P, hP, f, hf⟩ := exists_sameUniverse_idempotentCompletion C
  let : P.Quasicategory := hP
  exact ⟨P, f, (isRelativeFreeCocompletion_bot_idemShape_iff_isIdempotentCompletion f).2
    ⟨hP, hf⟩, hf⟩

end

end HigherToposTheory
