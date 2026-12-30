module

public import HigherToposTheory.Chapter5.PresheafEquivalenceCriterion
public import HigherToposTheory.Chapter2.OvercategoryChange
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter1.GeometricFunctorInvariance
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter5.FreeCocompletionProperty
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import HigherToposTheory.Chapter5.OvercategoryCompleteCompactness
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.PrintedPresheafDensity

/-!
# Presheaves on an overcategory

[HTT Corollary 5.1.6.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=351)
(April 9, 2017, printed pp. 333–334). For a small ∞-category `C` and any
diagram `p : K ⟶ C`, let `p' : K ⟶ P(C)` be the composite with the Yoneda
embedding `j : C ⟶ P(C)` and `f : C_{/p} ⟶ P(C)_{/p'}` the induced map.
Any small-colimit-preserving functor `F : P(C_{/p}) ⟶ P(C)_{/p'}` whose
restriction along the Yoneda embedding of `C_{/p}` is equivalent to `f`
(such `F` exists and is unique up to equivalence by Theorem 5.1.5.6) is
an equivalence of ∞-categories.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe s u v

namespace HigherToposTheory

noncomputable section

/-! ### Homotopy invariance of full faithfulness, complete compactness, and colimit generation -/

private def pointIhomIso (C : SSet.{v}) : (ihom (Δ[0] : SSet.{v})).obj C ≅ C :=
  Yoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun T ↦
      (((ihom.adjunction (Δ[0] : SSet.{v})).homEquiv T.unop C).symm.trans
        (Equiv.ofBijective (fun g ↦ lift (stdSimplex.isTerminalObj₀.from T.unop) (𝟙 T.unop) ≫ g)
          ⟨fun g₁ g₂ h ↦ by
            have hEq : snd (Δ[0] : SSet.{v}) T.unop ≫
                lift (stdSimplex.isTerminalObj₀.from T.unop) (𝟙 T.unop) = 𝟙 _ := by
              apply CartesianMonoidalCategory.hom_ext
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _
              · simp
            simpa [← Category.assoc, hEq] using congrArg (snd (Δ[0] : SSet.{v}) T.unop ≫ ·) h,
           fun h ↦ ⟨snd (Δ[0] : SSet.{v}) T.unop ≫ h, by simp [← Category.assoc]⟩⟩)).toIso)
      (fun {T U} α ↦ by
        ext g
        change lift (stdSimplex.isTerminalObj₀.from U.unop) (𝟙 U.unop) ≫
          uncurry (α.unop ≫ g) =
          α.unop ≫ lift (stdSimplex.isTerminalObj₀.from T.unop) (𝟙 T.unop) ≫ uncurry g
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

/-- Homotopic maps into a quasicategory have isomorphic values at every vertex. -/
private theorem vertex_iso_of_areHomotopic {K C : SSet.{v}} {f g : K ⟶ C}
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

/-- Full faithfulness is invariant under homotopy of maps into a quasicategory. -/
private theorem isFullyFaithful_iff_of_areHomotopic {K C : SSet.{v}} [C.Quasicategory]
    {f g : K ⟶ C} (h : AreHomotopic f g) :
    SimplicialMap.IsFullyFaithful f ↔ SimplicialMap.IsFullyFaithful g := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq f g).1 h)
  let J : SSet.{v} := SSet.coherentIso.{v}
  let H' : K ⟶ (ihom J).obj C := curry ((β_ J K).hom ≫ H)
  let ev (x : J _⦋0⦌) : (ihom J).obj C ⟶ C :=
    (pre (SSet.const x : (Δ[0] : SSet.{v}) ⟶ J)).app C ≫ (pointIhomIso C).hom
  have hEvEq (x : J _⦋0⦌) : H' ≫ ev x = lift (𝟙 K) (SSet.const x) ≫ H := by
    change curry ((β_ J K).hom ≫ H) ≫
      (pre (SSet.const x : (Δ[0] : SSet.{v}) ⟶ J)).app C ≫ (pointIhomIso C).hom = _
    rw [← Category.assoc]
    dsimp only [pointIhomIso]
    change lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫
      uncurry (curry ((β_ J K).hom ≫ H) ≫
        (pre (SSet.const x : (Δ[0] : SSet.{v}) ⟶ J)).app C) = _
    rw [uncurry_pre_app, uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
  have hEvCat (x : J _⦋0⦌) : SSet.categoricalEquivalences (ev x) :=
    SSet.categoricalEquivalences.comp_mem _ _
      ((SSet.categoricalEquivalences_iff_pre (SSet.const x)).1
        (coherentIso_endpoint_categoricalEquivalence x) C)
      (SSet.categoricalEquivalences.of_isIso _)
  have e0 : H' ≫ ev SSet.coherentIso.x₀ = f := (hEvEq SSet.coherentIso.x₀).trans h₀
  have e1 : H' ≫ ev SSet.coherentIso.x₁ = g := (hEvEq SSet.coherentIso.x₁).trans h₁
  rw [← e0, ← e1]
  have h0 := (SimplicialMap.postcomp_geometricEquivalence_iff H' (ev SSet.coherentIso.x₀)
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (hEvCat _))).1
  have h1 := (SimplicialMap.postcomp_geometricEquivalence_iff H' (ev SSet.coherentIso.x₁)
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (hEvCat _))).1
  exact h0.trans h1.symm

/-- Colimit generation is invariant under homotopy of maps into a quasicategory. -/
private theorem mapGeneratesUnderSmallColimits_iff_of_areHomotopic {K C : SSet.{v}}
    [C.Quasicategory] {f g : K ⟶ C} (h : AreHomotopic f g) :
    MapGeneratesUnderSmallColimits.{s} f ↔ MapGeneratesUnderSmallColimits.{s} g := by
  have forward {a b : K ⟶ C} (hab : AreHomotopic a b) (ha : MapGeneratesUnderSmallColimits.{s} a) :
      MapGeneratesUnderSmallColimits.{s} b := by
    intro P hPb hPstab
    apply ha P _ hPstab
    rintro _ ⟨k, rfl⟩
    obtain ⟨iso⟩ := vertex_iso_of_areHomotopic hab k
    exact hPstab.mem_of_iso iso.symm (hPb _ ⟨k, rfl⟩)
  exact ⟨forward h, forward h.symm⟩

/-! ### Overcategory universe lift and full-subcategory pullback factorization -/

/-- Universe lift commutes with forming the Book overcategory of a diagram. -/
public def uliftSimplicialOvercategoryIso {K C : SSet.{u}} (p : K ⟶ C) :
    (SSet.uliftFunctor.{v, u}).obj (simplicialOvercategory p) ≅
      simplicialOvercategory ((SSet.uliftFunctor.{v, u}).map p) :=
  (SSet.uliftFunctor.{v, u}).mapIso (simplicialOvercategoryIsoShared p) ≪≫
    uliftLeftJoinExtensionsIso.{u, v} p ≪≫
    (simplicialOvercategoryIsoShared ((SSet.uliftFunctor.{v, u}).map p)).symm

/-- The universe-lift comparison of overcategories commutes with the canonical projections. -/
public theorem uliftSimplicialOvercategoryIso_projection {K C : SSet.{u}} (p : K ⟶ C) :
    (uliftSimplicialOvercategoryIso.{u, v} p).hom ≫
        simplicialOvercategoryProjection ((SSet.uliftFunctor.{v, u}).map p) =
      (SSet.uliftFunctor.{v, u}).map (simplicialOvercategoryProjection p) := by
  unfold uliftSimplicialOvercategoryIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← simplicialOvercategoryIsoShared_projection ((SSet.uliftFunctor.{v, u}).map p),
    Iso.inv_hom_id_assoc, uliftLeftJoinExtensionsIso_projection,
    ← Functor.map_comp, simplicialOvercategoryIsoShared_projection]

/-- For a full subcategory `E ⊆ D` and a diagram `p₀ : K ⟶ E`, the induced map
`E_{/p₀} ⟶ pullback (D_{/(p₀ ≫ E.ι)} ⟶ D) E.ι` is an isomorphism of simplicial sets. -/
private def fullSubcategoryOvercategoryIsoPullback {K D : SSet.{v}}
    (R : ObjectProperty D.HomotopyCategory) (p₀ : K ⟶ (fullSubcategory D R : SSet.{v})) :
    simplicialOvercategory p₀ ≅
      pullback (simplicialOvercategoryProjection (p₀ ≫ (fullSubcategory D R).ι))
        (fullSubcategory D R).ι := by
  let E := fullSubcategory D R
  let π := simplicialOvercategoryProjection (p₀ ≫ E.ι)
  let P := pullback π E.ι
  let toP : simplicialOvercategory p₀ ⟶ P :=
    pullback.lift (simplicialOvercategoryPostcomp p₀ E.ι)
      (simplicialOvercategoryProjection p₀)
      (simplicialOvercategoryChange_projection p₀ (𝟙 K) E.ι (Category.id_comp _))
  let τ : HigherToposTheory.simplicialJoin P K ⟶ D :=
    (simplicialOvercategoryHomEquiv (p₀ ≫ E.ι) P (pullback.fst π E.ι)).val
  have hτ_inr : HigherToposTheory.simplicialJoinInr P K ≫ τ = p₀ ≫ E.ι :=
    (simplicialOvercategoryHomEquiv (p₀ ≫ E.ι) P (pullback.fst π E.ι)).property
  have hτ_inl : HigherToposTheory.simplicialJoinInl P K ≫ τ = pullback.snd π E.ι ≫ E.ι := by
    dsimp only [τ]
    rw [← simplicialOvercategoryProjection_homEquiv]
    exact pullback.condition
  have hτ_mem : Subcomplex.range τ ≤ E := by
    refine range_le_fullSubcategory_of_vertices R τ fun z ↦ ?_
    rcases simplicialJoin_vertex_mem_range P K z with ⟨w, rfl⟩ | ⟨k, rfl⟩
    · have hw : τ.app (op ⦋0⦌) ((HigherToposTheory.simplicialJoinInl P K).app (op ⦋0⦌) w) =
          (pullback.snd π E.ι ≫ E.ι).app (op ⦋0⦌) w :=
        congrArg (fun m : P ⟶ D ↦ m.app (op ⦋0⦌) w) hτ_inl
      rw [hw]
      exact (mem_fullSubcategory_obj_zero R _).1 ((pullback.snd π E.ι).app (op ⦋0⦌) w).property
    · have hk : τ.app (op ⦋0⦌) ((HigherToposTheory.simplicialJoinInr P K).app (op ⦋0⦌) k) =
          (p₀ ≫ E.ι).app (op ⦋0⦌) k :=
        congrArg (fun m : K ⟶ D ↦ m.app (op ⦋0⦌) k) hτ_inr
      rw [hk]
      exact (mem_fullSubcategory_obj_zero R _).1 (p₀.app (op ⦋0⦌) k).property
  let τ' : HigherToposTheory.simplicialJoin P K ⟶ (E : SSet.{v}) :=
    Subcomplex.lift τ hτ_mem
  have hτ' : τ' ≫ E.ι = τ := Subcomplex.lift_ι τ hτ_mem
  let fromP : P ⟶ simplicialOvercategory p₀ :=
    (simplicialOvercategoryHomEquiv p₀ P).symm ⟨τ', (cancel_mono E.ι).1 (by
      rw [Category.assoc, hτ', hτ_inr])⟩
  have hfromP_val : (simplicialOvercategoryHomEquiv p₀ P fromP).val = τ' := by
    dsimp only [fromP]
    rw [Equiv.apply_symm_apply]
  have hfromP_post : fromP ≫ simplicialOvercategoryPostcomp p₀ E.ι = pullback.fst π E.ι := by
    apply (simplicialOvercategoryHomEquiv (p₀ ≫ E.ι) P).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_postcomp, hfromP_val, hτ']
  have hfromP_proj : fromP ≫ simplicialOvercategoryProjection p₀ = pullback.snd π E.ι := by
    apply (cancel_mono E.ι).1
    rw [Category.assoc, ← simplicialOvercategoryChange_projection p₀ (𝟙 K) E.ι (Category.id_comp _),
      ← Category.assoc]
    change (fromP ≫ simplicialOvercategoryPostcomp p₀ E.ι) ≫ π = _
    rw [hfromP_post, pullback.condition]
  refine { hom := toP, inv := fromP, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (simplicialOvercategoryHomEquiv p₀ _).injective
    apply Subtype.ext
    apply (cancel_mono E.ι).1
    rw [← simplicialOvercategoryHomEquiv_postcomp, Category.assoc,
      hfromP_post, show toP ≫ pullback.fst π E.ι = simplicialOvercategoryPostcomp p₀ E.ι from
        pullback.lift_fst _ _ _,
      ← simplicialOvercategoryHomEquiv_postcomp, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, show toP ≫ pullback.fst π E.ι = simplicialOvercategoryPostcomp p₀ E.ι from
        pullback.lift_fst _ _ _, hfromP_post, Category.id_comp]
    · rw [Category.assoc, show toP ≫ pullback.snd π E.ι = simplicialOvercategoryProjection p₀ from
        pullback.lift_snd _ _ _, hfromP_proj, Category.id_comp]

private theorem fullSubcategoryOvercategoryIsoPullback_hom_fst {K D : SSet.{v}}
    (R : ObjectProperty D.HomotopyCategory) (p₀ : K ⟶ (fullSubcategory D R : SSet.{v})) :
    (fullSubcategoryOvercategoryIsoPullback R p₀).hom ≫
        pullback.fst (simplicialOvercategoryProjection (p₀ ≫ (fullSubcategory D R).ι))
          (fullSubcategory D R).ι =
      simplicialOvercategoryPostcomp p₀ (fullSubcategory D R).ι :=
  pullback.lift_fst _ _ _

private theorem simplicialOvercategory_eqToHom_homEquiv {K C Y : SSet.{v}}
    {a b : K ⟶ C} (h : a = b) (x : Y ⟶ simplicialOvercategory a) :
    (simplicialOvercategoryHomEquiv b Y
      (x ≫ eqToHom (congrArg simplicialOvercategory h))).val =
      (simplicialOvercategoryHomEquiv a Y x).val := by
  subst h
  simp

private theorem simplicialOvercategory_eqToHom_projection {K C : SSet.{v}}
    {a b : K ⟶ C} (h : a = b) :
    eqToHom (congrArg simplicialOvercategory h) ≫ simplicialOvercategoryProjection b =
      simplicialOvercategoryProjection a := by
  subst h
  simp

private theorem simplicialOvercategoryPostcomp_comp_eq {K C D E : SSet.{v}}
    (p : K ⟶ C) (q : C ⟶ D) (r : D ⟶ E) {s : C ⟶ E} (hs : q ≫ r = s) :
    simplicialOvercategoryPostcomp p q ≫ simplicialOvercategoryPostcomp (p ≫ q) r ≫
        eqToHom (congrArg simplicialOvercategory
          ((Category.assoc p q r).trans (congrArg (p ≫ ·) hs))) =
      simplicialOvercategoryPostcomp p s := by
  apply (simplicialOvercategoryHomEquiv (p ≫ s) _).injective
  apply Subtype.ext
  rw [← Category.assoc,
    simplicialOvercategory_eqToHom_homEquiv ((Category.assoc p q r).trans (congrArg (p ≫ ·) hs)),
    simplicialOvercategoryHomEquiv_postcomp,
    ← Category.id_comp (simplicialOvercategoryPostcomp p q),
    ← Category.id_comp (simplicialOvercategoryPostcomp p s),
    simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_postcomp,
    Category.assoc, hs]

private theorem categoricalEquivalences_toFullVertexImage {C D : SSet.{v}}
    [D.Quasicategory] (q : C ⟶ D) (hq : SimplicialMap.IsFullyFaithful q) :
    categoricalEquivalences (toFullVertexImage q) := by
  let R : ObjectProperty D.HomotopyCategory :=
    fun y ↦ HomotopyCategory.objEquiv y ∈ Set.range (q.app (op ⦋0⦌))
  let E := fullSubcategory D R
  let q₀ : C ⟶ E := toFullVertexImage q
  have hq₀_eq : q₀ ≫ E.ι = q := toFullVertexImage_ι q
  have hFF : SimplicialMap.IsFullyFaithful q₀ := by
    have hq' : SimplicialMap.IsFullyFaithful (q₀ ≫ E.ι) := hq₀_eq.symm ▸ hq
    have hi : SimplicialMap.IsFullyFaithful E.ι := isFullyFaithful_fullSubcategory_ι R
    rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hq' hi ⊢
    intro x y
    let : IsIso (homotopyHomMap E.ι (x := q₀.app (op ⦋0⦌) x) (y := q₀.app (op ⦋0⦌) y) rfl rfl) :=
      hi _ _
    have hcomp : IsIso (homotopyHomMap q₀ (x := x) (y := y) rfl rfl ≫
        homotopyHomMap E.ι (x := q₀.app (op ⦋0⦌) x) (y := q₀.app (op ⦋0⦌) y) rfl rfl) := by
      rw [homotopyHomMap_comp q₀ E.ι (q₀ ≫ E.ι) rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
      exact hq' x y
    exact (isIso_comp_right_iff _ _).1 hcomp
  have hES : SimplicialMap.IsEssentiallySurjective q₀ := by
    constructor
    intro y
    obtain ⟨x, hx⟩ := surjective_toFullVertexImage_vertices q (HomotopyCategory.objEquiv y)
    exact ⟨HomotopyCategory.mk x, ⟨eqToIso (congrArg HomotopyCategory.mk hx)⟩⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences q₀).1
    ((SimplicialMap.isGeometricEquivalence_iff q₀).2 ⟨hFF, hES⟩)

public section

/-- Postcomposition with a fully faithful functor of quasicategories induces a
fully faithful functor on overcategories. -/
theorem isFullyFaithful_simplicialOvercategoryPostcomp {K C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (p : K ⟶ C) (q : C ⟶ D)
    (hq : SimplicialMap.IsFullyFaithful q) :
    SimplicialMap.IsFullyFaithful (simplicialOvercategoryPostcomp p q) := by
  let R : ObjectProperty D.HomotopyCategory :=
    fun y ↦ HomotopyCategory.objEquiv y ∈ Set.range (q.app (op ⦋0⦌))
  let E := fullSubcategory D R
  let : (E : SSet.{v}).Quasicategory := fullSubcategory_quasicategory R
  let q₀ : C ⟶ E := toFullVertexImage q
  have hq₀_eq : q₀ ≫ E.ι = q := toFullVertexImage_ι q
  have hq₀_cat : categoricalEquivalences q₀ := categoricalEquivalences_toFullVertexImage q hq
  have h1 : categoricalEquivalences (simplicialOvercategoryPostcomp p q₀) :=
    categoricalEquivalences_simplicialOvercategoryPostcomp p q₀ hq₀_cat
  have hπ_inner : InnerFibration (simplicialOvercategoryProjection ((p ≫ q₀) ≫ E.ι)) :=
    (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _)))
  have h2 : SimplicialMap.IsFullyFaithful (simplicialOvercategoryPostcomp (p ≫ q₀) E.ι) := by
    rw [← fullSubcategoryOvercategoryIsoPullback_hom_fst R (p ≫ q₀)]
    exact (SimplicialMap.precomp_geometricEquivalence_iff _ _
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _))).1.2
      (isFullyFaithful_pullback_fst_of_innerFibration
        (simplicialOvercategoryProjection ((p ≫ q₀) ≫ E.ι)) E.ι
        (isFullyFaithful_fullSubcategory_ι R))
  have h2' : SimplicialMap.IsFullyFaithful
      (simplicialOvercategoryPostcomp (p ≫ q₀) E.ι ≫
        eqToHom (congrArg simplicialOvercategory
          ((Category.assoc p q₀ E.ι).trans (congrArg (p ≫ ·) hq₀_eq)))) :=
    (SimplicialMap.postcomp_geometricEquivalence_iff _ _
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _))).1.2 h2
  rw [← simplicialOvercategoryPostcomp_comp_eq p q₀ E.ι hq₀_eq]
  exact (SimplicialMap.precomp_geometricEquivalence_iff _ _
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ h1)).1.2 h2'

/-- A vertex of `D_{/(p ≫ q)}` whose projection lies in the vertex image of a fully
faithful functor `q : C ⟶ D` lies in the essential image of `C_{/p} ⟶ D_{/(p ≫ q)}`. -/
theorem exists_iso_simplicialOvercategoryPostcomp_of_projection_mem_range {K C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (p : K ⟶ C) (q : C ⟶ D)
    (hq : SimplicialMap.IsFullyFaithful q)
    (y : (simplicialOvercategory (p ≫ q)) _⦋0⦌)
    (hy : (simplicialOvercategoryProjection (p ≫ q)).app (op ⦋0⦌) y ∈ Set.range (q.app (op ⦋0⦌))) :
    ∃ x : (simplicialOvercategory p) _⦋0⦌,
      Nonempty (HomotopyCategory.mk ((simplicialOvercategoryPostcomp p q).app (op ⦋0⦌) x) ≅
        HomotopyCategory.mk y) := by
  let R : ObjectProperty D.HomotopyCategory :=
    fun z ↦ HomotopyCategory.objEquiv z ∈ Set.range (q.app (op ⦋0⦌))
  let E := fullSubcategory D R
  let : (E : SSet.{v}).Quasicategory := fullSubcategory_quasicategory R
  let q₀ : C ⟶ E := toFullVertexImage q
  have hq₀_eq : q₀ ≫ E.ι = q := toFullVertexImage_ι q
  have h1 : categoricalEquivalences (simplicialOvercategoryPostcomp p q₀) :=
    categoricalEquivalences_simplicialOvercategoryPostcomp p q₀
      (categoricalEquivalences_toFullVertexImage q hq)
  have hES : SimplicialMap.IsEssentiallySurjective (simplicialOvercategoryPostcomp p q₀) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ h1)).2
  let eqDiag : (p ≫ q₀) ≫ E.ι = p ≫ q := (Category.assoc p q₀ E.ι).trans (congrArg (p ≫ ·) hq₀_eq)
  let eDiag : simplicialOvercategory ((p ≫ q₀) ≫ E.ι) ≅ simplicialOvercategory (p ≫ q) :=
    eqToIso (congrArg simplicialOvercategory eqDiag)
  let y' : (simplicialOvercategory ((p ≫ q₀) ≫ E.ι)) _⦋0⦌ := eDiag.inv.app (op ⦋0⦌) y
  have hy'_proj : (simplicialOvercategoryProjection ((p ≫ q₀) ≫ E.ι)).app (op ⦋0⦌) y' =
      (simplicialOvercategoryProjection (p ≫ q)).app (op ⦋0⦌) y :=
    congrArg (fun m : simplicialOvercategory (p ≫ q) ⟶ D ↦ m.app (op ⦋0⦌) y)
      (simplicialOvercategory_eqToHom_projection eqDiag.symm)
  let yE : (E : SSet.{v}) _⦋0⦌ := ⟨(simplicialOvercategoryProjection (p ≫ q)).app (op ⦋0⦌) y,
    (mem_fullSubcategory_obj_zero R _).2 hy⟩
  let yP : (pullback (simplicialOvercategoryProjection ((p ≫ q₀) ≫ E.ι)) E.ι) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const y' : (Δ[0] : SSet.{v}) ⟶ _) (SSet.const yE)
      (by rw [SSet.const_comp, SSet.const_comp, hy'_proj]; rfl))
  let isoP := fullSubcategoryOvercategoryIsoPullback R (p ≫ q₀)
  let z : (simplicialOvercategory (p ≫ q₀)) _⦋0⦌ := isoP.inv.app (op ⦋0⦌) yP
  obtain ⟨xObj, ⟨isoXZ⟩⟩ := hES.mem_essImage (HomotopyCategory.mk z)
  let x : (simplicialOvercategory p) _⦋0⦌ := HomotopyCategory.objEquiv xObj
  refine ⟨x, ?_⟩
  let g := simplicialOvercategoryPostcomp (p ≫ q₀) E.ι ≫ eDiag.hom
  have hg_comp : simplicialOvercategoryPostcomp p q₀ ≫ g = simplicialOvercategoryPostcomp p q :=
    simplicialOvercategoryPostcomp_comp_eq p q₀ E.ι hq₀_eq
  have hgx : g.app (op ⦋0⦌) ((simplicialOvercategoryPostcomp p q₀).app (op ⦋0⦌) x) =
      (simplicialOvercategoryPostcomp p q).app (op ⦋0⦌) x :=
    congrArg (fun m : simplicialOvercategory p ⟶ simplicialOvercategory (p ≫ q) ↦
      m.app (op ⦋0⦌) x) hg_comp
  have hgz : g.app (op ⦋0⦌) z = y := by
    have hf : (simplicialOvercategoryPostcomp (p ≫ q₀) E.ι).app (op ⦋0⦌) z = y' := by
      have h1' : isoP.inv ≫ simplicialOvercategoryPostcomp (p ≫ q₀) E.ι =
          pullback.fst _ _ := by
        rw [← fullSubcategoryOvercategoryIsoPullback_hom_fst R (p ≫ q₀), Iso.inv_hom_id_assoc]
      have h2' := congrArg (fun m ↦ m.app (op ⦋0⦌) yP) h1'
      dsimp only [z]
      rw [show (simplicialOvercategoryPostcomp (p ≫ q₀) E.ι).app (op ⦋0⦌) (isoP.inv.app (op ⦋0⦌) yP) =
          (isoP.inv ≫ simplicialOvercategoryPostcomp (p ≫ q₀) E.ι).app (op ⦋0⦌) yP from rfl, h2']
      dsimp only [yP]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    change eDiag.hom.app (op ⦋0⦌) ((simplicialOvercategoryPostcomp (p ≫ q₀) E.ι).app (op ⦋0⦌) z) = y
    rw [hf]
    change (eDiag.inv ≫ eDiag.hom).app (op ⦋0⦌) y = y
    rw [eDiag.inv_hom_id]
    rfl
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hgx.symm) ≪≫
    (mapHomotopyCategory g).mapIso isoXZ ≪≫
    eqToIso (congrArg HomotopyCategory.mk hgz)⟩

/-! ### Small colimits in an overcategory -/

/-- If `C` is a quasicategory admitting `s`-small colimits, then every overcategory
`C_{/q}` admits `s`-small colimits (HTT Proposition 1.2.13.8 (1)). -/
theorem admitsSmallColimits_simplicialOvercategory {T C : SSet.{v}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{s} C) (q : T ⟶ C) :
    PresheafAmbient.AdmitsSmallColimits.{s} (simplicialOvercategory q) := by
  intro K _ d
  obtain ⟨c₀, hc₀, hcol₀⟩ := hC (d ≫ simplicialOvercategoryProjection q)
  let v₀ := (simplicialUndercategoryVertexEquiv (d ≫ simplicialOvercategoryProjection q)).symm ⟨c₀, hc₀⟩
  have hv₀ : IsInfinityColimit (d ≫ simplicialOvercategoryProjection q) v₀ := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    dsimp only [v₀]
    rwa [Equiv.apply_symm_apply]
  obtain ⟨f, hf, hfCol, _⟩ := exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp q d ⟨v₀, hv₀⟩
  exact ⟨f, hf, hfCol⟩

/-! ### HTT Corollary 5.1.6.12 -/

/-- The canonical diagram `p' : K ⟶ P(C)` obtained by postcomposing `p : K ⟶ C`
with the printed Yoneda embedding `j : C ⟶ P(C)`. -/
abbrev printedYonedaDiagram {K C : SSet.{u}} (p : K ⟶ C) :
    (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ printedPresheaves C :=
  (SSet.uliftFunctor.{u + 1, u}).map p ≫ printedYonedaEmbedding C

/-- The induced map `f : C_{/p} ⟶ P(C)_{/p'}` in HTT Corollary 5.1.6.12. -/
def printedYonedaOvercategoryMap {K C : SSet.{u}} (p : K ⟶ C) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialOvercategory p) ⟶
      simplicialOvercategory (printedYonedaDiagram p) :=
  (uliftSimplicialOvercategoryIso.{u, u + 1} p).hom ≫
    simplicialOvercategoryPostcomp ((SSet.uliftFunctor.{u + 1, u}).map p)
      (printedYonedaEmbedding C)

/-- The induced map `C_{/p} ⟶ P(C)_{/p'}` commutes with the overcategory projections
and the Yoneda embedding. -/
theorem printedYonedaOvercategoryMap_projection {K C : SSet.{u}} (p : K ⟶ C) :
    printedYonedaOvercategoryMap p ≫
        simplicialOvercategoryProjection (printedYonedaDiagram p) =
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialOvercategoryProjection p) ≫
        printedYonedaEmbedding C := by
  unfold printedYonedaOvercategoryMap
  rw [Category.assoc,
    simplicialOvercategoryChange_projection _ (𝟙 _) (printedYonedaEmbedding C) (Category.id_comp _),
    ← Category.assoc, uliftSimplicialOvercategoryIso_projection]

/-- The induced map `f : C_{/p} ⟶ P(C)_{/p'}` is fully faithful (condition (1) in
HTT Corollary 5.1.6.12). -/
theorem isFullyFaithful_printedYonedaOvercategoryMap {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) :
    SimplicialMap.IsFullyFaithful (printedYonedaOvercategoryMap p) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  unfold printedYonedaOvercategoryMap
  exact (SimplicialMap.precomp_geometricEquivalence_iff _ _
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences.of_isIso _))).1.2
    (isFullyFaithful_simplicialOvercategoryPostcomp _ (printedYonedaEmbedding C)
      (printedYonedaEmbedding_isFullyFaithful C))

private theorem admitsSmallColimits_printedPresheaves (C : SSet.{u}) :
    PresheafAmbient.AdmitsSmallColimits.{u} (printedPresheaves C) := by
  intro L hL d
  exact (isFreeCocompletion_printedYonedaEmbedding C).admits hL d

/-- Every vertex in the image of `f : C_{/p} ⟶ P(C)_{/p'}` is completely compact
(condition (2) in HTT Corollary 5.1.6.12). -/
theorem isCompletelyCompact_printedYonedaOvercategoryMap {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) (x : (simplicialOvercategory p) _⦋0⦌) :
    IsCompletelyCompact.{u}
      ((printedYonedaOvercategoryMap p).app (op ⦋0⦌) (ULift.up x)) := by
  refine IsCompletelyCompact.overcategory (admitsSmallColimits_printedPresheaves C)
    (printedYonedaDiagram p) _ ?_
  have hproj :
      (simplicialOvercategoryProjection (printedYonedaDiagram p)).app (op ⦋0⦌)
        ((printedYonedaOvercategoryMap p).app (op ⦋0⦌) (ULift.up x)) =
      printedYonedaVertex ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x) :=
    congrArg (fun m ↦ m.app (op ⦋0⦌) (ULift.up x)) (printedYonedaOvercategoryMap_projection p)
  intro L _ c hc
  exact (isCompletelyCompact_iff_of_iso (eqToIso (congrArg HomotopyCategory.mk hproj))).2
    (isCompletelyCompact_printedYonedaVertex ((simplicialOvercategoryProjection p).app (op ⦋0⦌) x))
    c hc

/-- The image of `f : C_{/p} ⟶ P(C)_{/p'}` generates `P(C)_{/p'}` under small colimits
(condition (3) in HTT Corollary 5.1.6.12). -/
theorem generatesUnderSmallColimits_printedYonedaOvercategoryMap {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) :
    MapGeneratesUnderSmallColimits.{u} (printedYonedaOvercategoryMap p) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let : (simplicialOvercategory (printedYonedaDiagram p)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (printedYonedaDiagram p)
  have hπ_rf : rightFibrations π :=
    (isRightFibration_iff_rightFibrations π).1 (isRightFibration_simplicialOvercategoryProjection _)
  intro P hPgen hPstab
  have hPall (Xbar : (simplicialOvercategory (printedYonedaDiagram p)) _⦋0⦌) :
      P (HomotopyCategory.mk Xbar) := by
    let X : (printedPresheaves C) _⦋0⦌ := π.app (op ⦋0⦌) Xbar
    let L := printedYonedaDensityIndex C X
    let : FunctorToTypes.Small.{u} L := printedYonedaDensityIndex_degreewiseSmall C X
    let qbar : simplicialRightCone L ⟶ printedPresheaves C := printedYonedaDensityCone C X
    have hqbar_col : IsColimitDiagram qbar := isColimitDiagram_printedYonedaDensityCone C X
    have hqbar_apex : simplicialRightConePoint.app L ≫ qbar = SSet.const X :=
      printedYonedaDensityCone_apex C X
    have hsq : CommSq (SSet.const Xbar : (Δ[0] : SSet.{u + 1}) ⟶ _)
        (simplicialRightConePoint.app L) π qbar :=
      ⟨by rw [SSet.const_comp, hqbar_apex]⟩
    have hlift := (rightAnodyneExtensions_simplicialJoinInr_point L π hπ_rf).sq_hasLift hsq
    let qbar' : simplicialRightCone L ⟶ simplicialOvercategory (printedYonedaDiagram p) :=
      hlift.exists_lift.some.l
    have hqbar'_apex : simplicialRightConePoint.app L ≫ qbar' = SSet.const Xbar :=
      hlift.exists_lift.some.fac_left
    have hqbar'_proj : qbar' ≫ π = qbar := hlift.exists_lift.some.fac_right
    have hqbar'_col : IsColimitDiagram qbar' :=
      isColimitDiagram_of_isColimitDiagram_comp_projection (printedYonedaDiagram p) qbar'
        (hqbar'_proj.symm ▸ hqbar_col)
    have hbase_mem : Subcomplex.range (simplicialRightConeDiagram.app L ≫ qbar') ≤
        fullSubcategory (simplicialOvercategory (printedYonedaDiagram p)) P := by
      refine range_le_fullSubcategory_of_vertices P _ fun l ↦ ?_
      let ybar := (simplicialRightConeDiagram.app L ≫ qbar').app (op ⦋0⦌) l
      have hybar_proj : π.app (op ⦋0⦌) ybar = printedYonedaVertex (printedYonedaDensityVertex l) := by
        have h1 : (simplicialRightConeDiagram.app L ≫ qbar') ≫ π =
            simplicialRightConeDiagram.app L ≫ qbar := by
          rw [Category.assoc, hqbar'_proj]
        have h2 := congrArg (fun m : L ⟶ printedPresheaves C ↦ m.app (op ⦋0⦌) l) h1
        exact h2.trans (by rw [printedYonedaDensityCone_diagram]; rfl)
      obtain ⟨z, ⟨iso⟩⟩ := exists_iso_simplicialOvercategoryPostcomp_of_projection_mem_range
        ((SSet.uliftFunctor.{u + 1, u}).map p) (printedYonedaEmbedding C)
        (printedYonedaEmbedding_isFullyFaithful C) ybar
        ⟨ULift.up (printedYonedaDensityVertex l), hybar_proj.symm⟩
      let w : ((SSet.uliftFunctor.{u + 1, u}).obj (simplicialOvercategory p)) _⦋0⦌ :=
        (uliftSimplicialOvercategoryIso.{u, u + 1} p).inv.app (op ⦋0⦌) z
      have hfw : (printedYonedaOvercategoryMap p).app (op ⦋0⦌) w =
          (simplicialOvercategoryPostcomp ((SSet.uliftFunctor.{u + 1, u}).map p)
            (printedYonedaEmbedding C)).app (op ⦋0⦌) z := by
        have hinv : (uliftSimplicialOvercategoryIso.{u, u + 1} p).inv ≫
            printedYonedaOvercategoryMap p =
            simplicialOvercategoryPostcomp ((SSet.uliftFunctor.{u + 1, u}).map p)
              (printedYonedaEmbedding C) := by
          unfold printedYonedaOvercategoryMap
          rw [Iso.inv_hom_id_assoc]
        exact congrArg (fun m ↦ m.app (op ⦋0⦌) z) hinv
      exact hPstab.mem_of_iso iso (hfw ▸ hPgen _ ⟨w, rfl⟩)
    let baseMap : L ⟶ (fullSubcategory (simplicialOvercategory (printedYonedaDiagram p)) P : SSet.{u + 1}) :=
      Subcomplex.lift (simplicialRightConeDiagram.app L ≫ qbar') hbase_mem
    have hapex_eq : qbar'.app (op ⦋0⦌) (simplicialRightConeVertex L) = Xbar :=
      (SSet.yonedaEquiv_comp (simplicialRightConePoint.app L) qbar').symm.trans
        ((congrArg SSet.yonedaEquiv hqbar'_apex).trans (SSet.yonedaEquiv_const Xbar))
    exact congrArg HomotopyCategory.mk hapex_eq ▸
      hPstab.mem_apex baseMap qbar' (Subcomplex.lift_ι _ _).symm hqbar'_col
  apply top_le_iff.mp
  intro d x _
  exact (mem_fullSubcategory_obj P x).2 fun a ↦ hPall ((simplicialOvercategory _).map a.op x)

/-- Existence of the colimit-preserving functor `F : P(C_{/p}) ⟶ P(C)_{/p'}` in
HTT Corollary 5.1.6.12 (via Theorem 5.1.5.6 and Proposition 1.2.13.8 (1)). -/
theorem exists_presheafOvercategoryFunctor {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    ∃ F : printedPresheaves (simplicialOvercategory p) ⟶
        simplicialOvercategory (printedYonedaDiagram p),
      PresheafUniversalProperty.PreservesSmallColimits F ∧
      AreHomotopic (printedYonedaEmbedding (simplicialOvercategory p) ≫ F)
        (printedYonedaOvercategoryMap p) := by
  let : (simplicialOvercategory (printedYonedaDiagram p)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hAdmits : AdmitsColimitsIndexedBy smallShapes.{u, u + 1}
      (simplicialOvercategory (printedYonedaDiagram p)) := by
    intro L hL d
    let : FunctorToTypes.Small.{u} L := hL
    exact admitsSmallColimits_simplicialOvercategory (admitsSmallColimits_printedPresheaves C)
      (printedYonedaDiagram p) d
  obtain ⟨F, hF, hHom⟩ :=
    (isFreeCocompletion_printedYonedaEmbedding (simplicialOvercategory p)).exists_extension
      hAdmits (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
      (g := printedYonedaOvercategoryMap p)
  exact ⟨F, fun {L} hL q hq ↦ hF hL q hq, hHom⟩

/-- Uniqueness up to homotopy of the colimit-preserving functor `F : P(C_{/p}) ⟶ P(C)_{/p'}`
in HTT Corollary 5.1.6.12 (via Theorem 5.1.5.6). -/
theorem areHomotopic_presheafOvercategoryFunctor {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C)
    {F F' : printedPresheaves (simplicialOvercategory p) ⟶
      simplicialOvercategory (printedYonedaDiagram p)}
    (hF : PresheafUniversalProperty.PreservesSmallColimits F)
    (hF' : PresheafUniversalProperty.PreservesSmallColimits F')
    (hHom : AreHomotopic (printedYonedaEmbedding (simplicialOvercategory p) ≫ F)
      (printedYonedaOvercategoryMap p))
    (hHom' : AreHomotopic (printedYonedaEmbedding (simplicialOvercategory p) ≫ F')
      (printedYonedaOvercategoryMap p)) :
    AreHomotopic F F' := by
  let : (simplicialOvercategory (printedYonedaDiagram p)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hAdmits : AdmitsColimitsIndexedBy smallShapes.{u, u + 1}
      (simplicialOvercategory (printedYonedaDiagram p)) := by
    intro L hL d
    let : FunctorToTypes.Small.{u} L := hL
    exact admitsSmallColimits_simplicialOvercategory (admitsSmallColimits_printedPresheaves C)
      (printedYonedaDiagram p) d
  exact (isFreeCocompletion_printedYonedaEmbedding (simplicialOvercategory p)).areHomotopic_of_comp
    hAdmits (fun {L} hL q hq ↦ let : FunctorToTypes.Small.{u} L := hL; hF q hq)
    (fun {L} hL q hq ↦ let : FunctorToTypes.Small.{u} L := hL; hF' q hq)
    (hHom.trans hHom'.symm)

/-- **HTT Corollary 5.1.6.12.** Let `C` be a small ∞-category, `p : K ⟶ C` a diagram,
`p' = j ∘ p : K ⟶ P(C)`, and `f : C_{/p} ⟶ P(C)_{/p'}` the induced map. Any
small-colimit-preserving functor `F : P(C_{/p}) ⟶ P(C)_{/p'}` with `F ∘ j' ≃ f`
is an equivalence of ∞-categories. -/
theorem isCategoricalEquivalence_presheafOvercategoryFunctor {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C)
    (F : printedPresheaves (simplicialOvercategory p) ⟶
      simplicialOvercategory (printedYonedaDiagram p))
    (hF : PresheafUniversalProperty.PreservesSmallColimits F)
    (hHom : AreHomotopic (printedYonedaEmbedding (simplicialOvercategory p) ≫ F)
      (printedYonedaOvercategoryMap p)) :
    SimplicialMap.IsCategoricalEquivalence F := by
  let : (simplicialOvercategory (printedYonedaDiagram p)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine (isCategoricalEquivalence_printedPresheafFunctor_iff (simplicialOvercategory p) F hF).2
    ⟨?_, ?_, ?_⟩
  · exact (isFullyFaithful_iff_of_areHomotopic hHom).2
      (isFullyFaithful_printedYonedaOvercategoryMap p)
  · intro x
    obtain ⟨iso⟩ := vertex_iso_of_areHomotopic hHom (ULift.up x)
    exact (isCompletelyCompact_iff_of_iso iso).2
      (isCompletelyCompact_printedYonedaOvercategoryMap p x)
  · exact (mapGeneratesUnderSmallColimits_iff_of_areHomotopic hHom).2
      (generatesUnderSmallColimits_printedYonedaOvercategoryMap p)

/-- **HTT Corollary 5.1.6.12** in Joyal's weak categorical equivalence predicate. -/
theorem categoricalEquivalences_presheafOvercategoryFunctor {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C)
    (F : printedPresheaves (simplicialOvercategory p) ⟶
      simplicialOvercategory (printedYonedaDiagram p))
    (hF : PresheafUniversalProperty.PreservesSmallColimits F)
    (hHom : AreHomotopic (printedYonedaEmbedding (simplicialOvercategory p) ≫ F)
      (printedYonedaOvercategoryMap p)) :
    categoricalEquivalences F :=
  (isCategoricalEquivalence_presheafOvercategoryFunctor p F hF hHom).categoricalEquivalences

end
end
end HigherToposTheory
