module

public import HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter1.GeometricFunctorInvariance
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FreeCocompletionProperty
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.RepresentableSliceComparison
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.PresheafAmbient

/-!
# Characterization of equivalences out of presheaf ∞-categories

[HTT Corollary 5.1.6.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=351)
(April 9, 2017, printed p. 333). A small-colimit-preserving functor out of a
presheaf ∞-category is a categorical equivalence if and only if its restriction
along the Yoneda embedding is fully faithful, sends every vertex to a completely
compact object, and generates the target under small colimits.
-/

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe s u v w

namespace HigherToposTheory

noncomputable section

private theorem isFullyFaithful_of_comp_fullSubcategory {X Y : SSet.{v}} [Y.Quasicategory]
    {P : ObjectProperty Y.HomotopyCategory} {f : X ⟶ (fullSubcategory Y P : SSet.{v})}
    (h : SimplicialMap.IsFullyFaithful (f ≫ (fullSubcategory Y P).ι)) :
    SimplicialMap.IsFullyFaithful f := by
  let i := (fullSubcategory Y P).ι
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι P
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at h hi ⊢
  intro x y
  let : IsIso (homotopyHomMap i (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) :=
    hi (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  have hcomp : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl ≫
      homotopyHomMap i (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) := by
    rw [homotopyHomMap_comp f i _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
    exact h x y
  exact (isIso_comp_right_iff _ _).1 hcomp

private theorem isFullyFaithful_comp_of_categoricalEquivalences {X Y Z : SSet.{v}}
    (f : X ⟶ Y) (e : Y ⟶ Z) (hf : SimplicialMap.IsFullyFaithful f)
    (he : categoricalEquivalences e) :
    SimplicialMap.IsFullyFaithful (f ≫ e) :=
  (SimplicialMap.postcomp_geometricEquivalence_iff f e
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)).1.2 hf

private theorem isInitial_apex_iso {K C : SSet.{v}} [C.Quasicategory]
    {d : K ⟶ C} {c₁ c₂ : simplicialRightCone K ⟶ C}
    (h₁ : simplicialRightConeDiagram.app K ≫ c₁ = d)
    (h₂ : simplicialRightConeDiagram.app K ≫ c₂ = d)
    (hc₁ : IsColimitDiagram c₁) (hc₂ : IsColimitDiagram c₂) :
    Nonempty (HomotopyCategory.mk (c₁.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      HomotopyCategory.mk (c₂.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
  let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let v₁ : (simplicialUndercategory d) _⦋0⦌ := (simplicialUndercategoryVertexEquiv d).symm ⟨c₁, h₁⟩
  let v₂ : (simplicialUndercategory d) _⦋0⦌ := (simplicialUndercategoryVertexEquiv d).symm ⟨c₂, h₂⟩
  have hv₁ : SimplicialMap.IsHInitial v₁ :=
    IsInfinityColimit.isHInitial (by
      rw [isInfinityColimit_iff_isColimitDiagram]
      dsimp only [v₁]
      rwa [Equiv.apply_symm_apply])
  have hv₂ : SimplicialMap.IsHInitial v₂ :=
    IsInfinityColimit.isHInitial (by
      rw [isInfinityColimit_iff_isColimitDiagram]
      dsimp only [v₂]
      rwa [Equiv.apply_symm_apply])
  obtain ⟨i₁⟩ := hv₁.isInitial_homotopyCategory
  obtain ⟨i₂⟩ := hv₂.isInitial_homotopyCategory
  let iso : HomotopyCategory.mk v₁ ≅ HomotopyCategory.mk v₂ := i₁.uniqueUpToIso i₂
  let π := simplicialUndercategoryProjection d
  have hproj (c : simplicialRightCone K ⟶ C) (hc : simplicialRightConeDiagram.app K ≫ c = d) :
      π.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩) =
        c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    let v := (simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩
    have h := simplicialUndercategoryProjection_homEquiv d (SSet.yonedaEquiv.symm v)
    rw [← simplicialUndercategoryVertexEquiv_apply_val] at h
    dsimp only [v] at h
    rw [Equiv.apply_symm_apply] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
    exact h'.trans (SSet.yonedaEquiv_comp (simplicialRightConePoint.app K) c)
  have hp₁ := hproj c₁ h₁
  have hp₂ := hproj c₂ h₂
  refine ⟨eqToIso (congrArg HomotopyCategory.mk hp₁.symm) ≪≫
    (mapHomotopyCategory π).mapIso iso ≪≫ eqToIso (congrArg HomotopyCategory.mk hp₂)⟩

private theorem simplicialRightCone_vertex_cases {K : SSet.{v}}
    (z : (simplicialRightCone K) _⦋0⦌) :
    (∃ k : K _⦋0⦌, (simplicialRightConeDiagram.app K).app (op ⦋0⦌) k = z) ∨
      z = simplicialRightConeVertex K := by
  rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{v}) z with ⟨k, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨k, rfl⟩
  · right
    have ha : (SSet.const a : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have h := congrArg (fun u : (Δ[0] : SSet.{v}) ⟶ Δ[0] ↦
      SSet.yonedaEquiv (u ≫ simplicialRightConePoint.app K)) ha
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Category.id_comp] at h
    exact h

private theorem geometric_counit_iff {B T : SSet.{v}} {P Q : Over B}
    (h : LeftFibrationCovariantZigzag P Q) (i : T ⟶ B) :
    simplicialGeometricWeakEquivalences (pullback.fst P.hom i) ↔
      simplicialGeometricWeakEquivalences (pullback.fst Q.hom i) := by
  have hh := h.geometric_restriction_iff i
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at hh
  exact hh

private theorem geometric_rightMap_of_categoricalEquivalence {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] (q : X ⟶ Y) (hq : categoricalEquivalences q)
    (a b : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap q a b) := by
  have hff : SimplicialMap.IsFullyFaithful q :=
    ((SimplicialMap.isGeometricEquivalence_iff q).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences q hq)).1
  have hinv := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap q).1
    hff a b
  have hshared := simplicialGeometricWeakEquivalences_of_homotopyInverse hinv
  have hnat := rightMappingSpaceIso_naturality q a b
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
    (rightMappingSpaceIso (q.app (op ⦋0⦌) a) (q.app (op ⦋0⦌) b)).hom, hnat,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact hshared

public section

/-- Complete compactness is preserved by categorical equivalences of quasicategories. -/
theorem IsCompletelyCompact.of_categoricalEquivalence {B C : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] {F : B ⟶ C}
    (hF : categoricalEquivalences F) {x : B _⦋0⦌} (hx : IsCompletelyCompact.{s, v} x) :
    IsCompletelyCompact.{s, v} (F.app (op ⦋0⦌) x) := by
  obtain ⟨G, hGF, hFG⟩ := (categoricalEquivalences_iff_exists_inverse F).1 hF
  have hG : categoricalEquivalences G :=
    (categoricalEquivalences_iff_exists_inverse G).2 ⟨F, hFG, hGF⟩
  have hGF' : AreHomotopic (F ≫ G) (𝟙 B) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hGF
  have hiso : Nonempty (HomotopyCategory.mk ((F ≫ G).app (op ⦋0⦌) x) ≅ HomotopyCategory.mk x) := by
    obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hGF'
    have he := (mapHomotopyCategory (evalAtVertex x B)).mapIso e
    have h1 : (mapHomotopyCategory (evalAtVertex x B)).obj
        (HomotopyCategory.mk (functionSpaceVertexEquiv B B (F ≫ G))) =
        HomotopyCategory.mk ((F ≫ G).app (op ⦋0⦌) x) :=
      congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv (F ≫ G) x)
    have h2 : (mapHomotopyCategory (evalAtVertex x B)).obj
        (HomotopyCategory.mk (functionSpaceVertexEquiv B B (𝟙 B))) =
        HomotopyCategory.mk x :=
      congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv (𝟙 B) x)
    exact ⟨eqToIso h1.symm ≪≫ he ≪≫ eqToIso h2⟩
  obtain ⟨iso⟩ := hiso
  have hGFx : IsCompletelyCompact.{s, v} (G.app (op ⦋0⦌) (F.app (op ⦋0⦌) x)) :=
    (isCompletelyCompact_iff_of_iso iso).2 hx
  intro K _ c hc
  let i := simplicialRightConeDiagram.app K
  have hcG : IsColimitDiagram (c ≫ G) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences hG c).2 hc
  have h1 := hGFx (c ≫ G) hcG
  have hz₁ := fixedSource_zigzag_pointUnder (F.app (op ⦋0⦌) x)
  have hz₂ := pointUnderComparison_pullback_zigzag G (F.app (op ⦋0⦌) x) c
    (fun k ↦ geometric_rightMap_of_categoricalEquivalence G hG _ _)
  have hz₃ := fixedSource_zigzag_pointUnder (G.app (op ⦋0⦌) (F.app (op ⦋0⦌) x))
  have hchain : LeftFibrationCovariantZigzag
      ((Over.pullback c).obj (Over.mk (fixedSourceArrowsTarget (F.app (op ⦋0⦌) x))))
      ((Over.pullback (c ≫ G)).obj (Over.mk (fixedSourceArrowsTarget (G.app (op ⦋0⦌) (F.app (op ⦋0⦌) x))))) :=
    Relation.EqvGen.trans _ _ _ (zigzag_pullback c hz₁)
      (Relation.EqvGen.trans _ _ _ hz₂ (Relation.EqvGen.symm _ _ (zigzag_pullback (c ≫ G) hz₃)))
  exact (geometric_counit_iff hchain i).2 h1

set_option backward.isDefEq.respectTransparency false in
/-- Every lifted representable vertex is completely compact in the ambient presheaf ∞-category. -/
theorem isCompletelyCompact_ambientYoneda (A : SSet.{u}) (a : A _⦋0⦌) :
    IsCompletelyCompact.{u, max (u + 1) w}
      ((PresheafAmbient.yoneda.{u, w} A).app (op ⦋0⦌) (ULift.up (ULift.up a))) := by
  intro K hK c hc
  let L := SSet.uliftFunctor.{w, u + 1}
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hK d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u + 1}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e : L.obj J ≅ K := IndAmbient.shrinkLiftIso.{u + 1, w} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    let : Small.{u} (K.obj d) := hK d
    small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
  let t := simplicialRightConeFunctor.map e.hom
  let q := IndAmbient.descendCone.{u + 1, w} (t ≫ c)
  have hLift : IndAmbient.liftCone.{u + 1, w} q = t ≫ c := IndAmbient.liftCone_descendCone _
  have hq : IsColimitDiagram q :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, w} q).1
      (hLift.symm ▸ (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc)
  have hcompact := isCompletelyCompact_printedYonedaVertex a q hq
  have hlifted := IndAmbient.geometric_pullback_liftCone
    (fixedSourceArrowsTarget (printedYonedaVertex a)) q
    (fixedSourceArrowsTarget (X := PresheafAmbient.presheaves.{u, w} A)
      (ULift.up (printedYonedaVertex a)))
    (IndAmbient.liftFixedSourceIso.{u + 1, w} (printedYonedaVertex a))
    (IndAmbient.liftFixedSourceIso_target.{u + 1, w} (printedYonedaVertex a))
    hcompact
  rw [hLift] at hlifted
  let p := fixedSourceArrowsTarget (X := PresheafAmbient.presheaves.{u, w} A)
    (ULift.up (printedYonedaVertex a))
  let j := simplicialRightConeDiagram.app K
  let j' := simplicialRightConeDiagram.app (L.obj J)
  have hj : j' ≫ t = e.hom ≫ j := (simplicialRightConeDiagram.naturality e.hom).symm
  let te := simplicialRightConeFunctor.mapIso e
  have hte_hom : te.hom = t := rfl
  have hj_inv : j ≫ te.inv = e.inv ≫ j' := by
    have h := (simplicialRightConeDiagram.naturality e.inv).symm
    exact h
  let pb₁ : pullback p (t ≫ c) ≅ pullback p c :=
    { hom := pullback.lift (pullback.fst p (t ≫ c)) (pullback.snd p (t ≫ c) ≫ t)
        (by rw [Category.assoc, pullback.condition])
      inv := pullback.lift (pullback.fst p c) (pullback.snd p c ≫ te.inv) (by
        rw [Category.assoc, ← Category.assoc te.inv, ← hte_hom, te.inv_hom_id, Category.id_comp,
          pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · simp [← hte_hom, Category.assoc]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · simp [← hte_hom, Category.assoc] }
  let pb₂ : pullback (pullback.snd p (t ≫ c)) j' ≅ pullback (pullback.snd p c) j :=
    { hom := pullback.lift (pullback.fst (pullback.snd p (t ≫ c)) j' ≫ pb₁.hom)
        (pullback.snd (pullback.snd p (t ≫ c)) j' ≫ e.hom) (by
          simp only [pb₁, Category.assoc, pullback.lift_snd, ← hj]
          rw [← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc])
      inv := pullback.lift (pullback.fst (pullback.snd p c) j ≫ pb₁.inv)
        (pullback.snd (pullback.snd p c) j ≫ e.inv) (by
          simp only [pb₁, Category.assoc, pullback.lift_snd, ← hj_inv]
          rw [← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp [Category.assoc]
        · simp [Category.assoc]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp [Category.assoc]
        · simp [Category.assoc] }
  have hcomm : pb₂.hom ≫ pullback.fst (pullback.snd p c) j =
      pullback.fst (pullback.snd p (t ≫ c)) j' ≫ pb₁.hom :=
    pullback.lift_fst _ _ _
  let : IsIso pb₁.hom := ⟨⟨pb₁.inv, pb₁.hom_inv_id, pb₁.inv_hom_id⟩⟩
  let : IsIso pb₂.hom := ⟨⟨pb₂.inv, pb₂.hom_inv_id, pb₂.inv_hom_id⟩⟩
  change simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p c) j)
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso pb₂.hom, hcomm,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact hlifted

/-- Generation under small colimits is preserved by postcomposition with a categorical
equivalence of quasicategories. -/
theorem MapGeneratesUnderSmallColimits.comp_of_categoricalEquivalence {S B C : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] {j : S ⟶ B} {F : B ⟶ C}
    (hj : MapGeneratesUnderSmallColimits.{s} j) (hF : categoricalEquivalences F) :
    MapGeneratesUnderSmallColimits.{s} (j ≫ F) := by
  intro P hPgen hPstab
  let Q : ObjectProperty B.HomotopyCategory := fun x ↦ P ((mapHomotopyCategory F).obj x)
  have hQgen : ∀ x ∈ Set.range (j.app (op ⦋0⦌)), Q (HomotopyCategory.mk x) := by
    rintro _ ⟨s, rfl⟩
    exact hPgen _ ⟨s, rfl⟩
  have hQstab : IsStableUnderSmallColimits.{s} Q := by
    intro K _ p c hpc hc
    let p' : K ⟶ (fullSubcategory C P : SSet.{v}) :=
      Subcomplex.lift (p ≫ (fullSubcategory B Q).ι ≫ F)
        (range_le_fullSubcategory_of_vertices P _ fun k ↦ by
          have hk := (mem_fullSubcategory_obj_zero Q _).1 (p.app (op ⦋0⦌) k).property
          exact hk)
    have hp' : simplicialRightConeDiagram.app K ≫ (c ≫ F) = p' ≫ (fullSubcategory C P).ι := by
      rw [← Category.assoc, hpc, Category.assoc]
      exact (Subcomplex.lift_ι _ _).symm
    have hcF : IsColimitDiagram (c ≫ F) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences hF c).2 hc
    obtain ⟨cF', _, hcF'⟩ := hPstab p' (c ≫ F) hp' hcF
    have hmem : Subcomplex.range c ≤ fullSubcategory B Q := by
      refine range_le_fullSubcategory_of_vertices Q c fun z ↦ ?_
      change P (HomotopyCategory.mk ((c ≫ F).app (op ⦋0⦌) z))
      rw [← hcF']
      exact (mem_fullSubcategory_obj_zero P _).1 (cF'.app (op ⦋0⦌) z).property
    refine ⟨Subcomplex.lift c hmem, ?_, Subcomplex.lift_ι c hmem⟩
    apply (cancel_mono (fullSubcategory B Q).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, hpc]
  have hQtop : fullSubcategory B Q = ⊤ := hj Q hQgen hQstab
  have hES : SimplicialMap.IsEssentiallySurjective F :=
    ((SimplicialMap.isGeometricEquivalence_iff F).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F hF)).2
  have hPall (y : C _⦋0⦌) : P (HomotopyCategory.mk y) := by
    obtain ⟨x, ⟨iso⟩⟩ := hES.mem_essImage (HomotopyCategory.mk y)
    have hx : Q x := by
      have hmem : HomotopyCategory.objEquiv x ∈ (fullSubcategory B Q).obj (op ⦋0⦌) := by
        rw [hQtop]
        trivial
      exact (mem_fullSubcategory_obj_zero Q _).1 hmem
    exact hPstab.mem_of_iso (x := F.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)) (y := y) iso hx
  apply top_le_iff.mp
  intro d x _
  exact (mem_fullSubcategory_obj P x).2 fun a ↦ hPall (C.map a.op x)

/-- **HTT Corollary 5.1.6.11.** Let `S` be a small simplicial set, `C` an ∞-category,
and `F : P(S) ⟶ C` a small-colimit-preserving functor. Then `F` is a categorical
equivalence if and only if:
1. `F ∘ j` is fully faithful,
2. `(F ∘ j)(s)` is completely compact for every vertex `s` of `S`, and
3. the image of `F ∘ j` generates `C` under small colimits. -/
theorem isCategoricalEquivalence_presheafFunctor_iff (A : SSet.{u})
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (F : PresheafAmbient.presheaves.{u, w} A ⟶ C)
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F) :
    SimplicialMap.IsCategoricalEquivalence F ↔
      SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, w} A ≫ F) ∧
      (∀ a : A _⦋0⦌, IsCompletelyCompact.{u}
        ((PresheafAmbient.yoneda.{u, w} A ≫ F).app (op ⦋0⦌) (ULift.up (ULift.up a)))) ∧
      MapGeneratesUnderSmallColimits.{u} (PresheafAmbient.yoneda.{u, w} A ≫ F) := by
  constructor
  · intro hEquiv
    have hCat : categoricalEquivalences F := hEquiv.categoricalEquivalences
    refine ⟨isFullyFaithful_comp_of_categoricalEquivalences _ F (isFullyFaithful_ambientYoneda A) hCat,
      fun a ↦ IsCompletelyCompact.of_categoricalEquivalence hCat (isCompletelyCompact_ambientYoneda A a),
      (PresheafAmbient.yoneda_generatesUnderSmallColimits A).comp_of_categoricalEquivalence hCat⟩
  · rintro ⟨hf, hcompact, hgen⟩
    have hFF : SimplicialMap.IsFullyFaithful F :=
      isFullyFaithful_presheafFunctor A F hF hf hcompact
    let P : ObjectProperty C.HomotopyCategory := fun y ↦
      ∃ X : (PresheafAmbient.presheaves.{u, w} A) _⦋0⦌,
        Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) X) ≅ y)
    let E := fullSubcategory C P
    let : (E : SSet.{max (u + 1) w}).Quasicategory := fullSubcategory_quasicategory P
    let F₀ : PresheafAmbient.presheaves.{u, w} A ⟶ E :=
      Subcomplex.lift F (range_le_fullSubcategory_of_vertices P F fun X ↦ ⟨X, ⟨Iso.refl _⟩⟩)
    have hF₀ : F₀ ≫ E.ι = F := Subcomplex.lift_ι _ _
    have hF₀FF : SimplicialMap.IsFullyFaithful F₀ :=
      isFullyFaithful_of_comp_fullSubcategory (hF₀.symm ▸ hFF)
    have hF₀ES : SimplicialMap.IsEssentiallySurjective F₀ := by
      constructor
      intro y
      have hy : P (HomotopyCategory.mk (HomotopyCategory.objEquiv y).val) :=
        (mem_fullSubcategory_obj_zero P _).1 (HomotopyCategory.objEquiv y).property
      obtain ⟨X, ⟨iso⟩⟩ := hy
      obtain ⟨hι⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
      have heq : (mapHomotopyCategory E.ι).obj ((mapHomotopyCategory F₀).obj (HomotopyCategory.mk X)) =
          HomotopyCategory.mk (F.app (op ⦋0⦌) X) := by
        change HomotopyCategory.mk ((F₀ ≫ E.ι).app (op ⦋0⦌) X) = _
        rw [hF₀]
      have hisoE : (mapHomotopyCategory E.ι).obj ((mapHomotopyCategory F₀).obj (HomotopyCategory.mk X)) ≅
          (mapHomotopyCategory E.ι).obj y :=
        eqToIso heq ≪≫ iso
      exact ⟨HomotopyCategory.mk X, ⟨hι.preimageIso hisoE⟩⟩
    have hF₀Cat : categoricalEquivalences F₀ :=
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F₀).1
        ((SimplicialMap.isGeometricEquivalence_iff F₀).2 ⟨hF₀FF, hF₀ES⟩)
    have hEAdmits : AdmitsColimitsIndexedBy smallShapes.{u, max (u + 1) w} (E : SSet.{max (u + 1) w}) :=
      (admitsColimitsIndexedBy_presheaves.{u, w} A).of_categoricalEquivalences hF₀Cat
    have hEιPres : PreservesColimitsIndexedBy smallShapes.{u, max (u + 1) w} E.ι :=
      (preservesColimitsIndexedBy_comp_iff hF₀Cat E.ι).1 (by
        rw [hF₀]
        intro K hK q hq
        let : FunctorToTypes.Small.{u} K := hK
        exact hF q hq)
    have hPstab : IsStableUnderSmallColimits.{u} P := by
      intro K hK p c hpc hc
      obtain ⟨qE, hqE, hqEcol⟩ := hEAdmits hK p
      have hqEιcol : IsColimitDiagram (qE ≫ E.ι) := hEιPres hK qE hqEcol
      have hqEιbase : simplicialRightConeDiagram.app K ≫ (qE ≫ E.ι) = p ≫ E.ι := by
        rw [← Category.assoc, hqE]
      obtain ⟨iso⟩ := isInitial_apex_iso hqEιbase hpc hqEιcol hc
      have hapexE : P (HomotopyCategory.mk ((qE ≫ E.ι).app (op ⦋0⦌) (simplicialRightConeVertex K))) :=
        (mem_fullSubcategory_obj_zero P _).1 (qE.app (op ⦋0⦌) (simplicialRightConeVertex K)).property
      obtain ⟨X, ⟨isoX⟩⟩ := hapexE
      have hapex : P (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) :=
        ⟨X, ⟨isoX ≪≫ iso⟩⟩
      have hmem : Subcomplex.range c ≤ E := by
        refine range_le_fullSubcategory_of_vertices P c fun z ↦ ?_
        rcases simplicialRightCone_vertex_cases z with ⟨k, rfl⟩ | rfl
        · have hk : c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) =
              (p ≫ E.ι).app (op ⦋0⦌) k :=
            congrArg (fun m : K ⟶ C ↦ m.app (op ⦋0⦌) k) hpc
          rw [hk]
          exact (mem_fullSubcategory_obj_zero P _).1 (p.app (op ⦋0⦌) k).property
        · exact hapex
      refine ⟨Subcomplex.lift c hmem, ?_, Subcomplex.lift_ι c hmem⟩
      apply (cancel_mono E.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, hpc]
    have hPgen : ∀ x ∈ Set.range ((PresheafAmbient.yoneda.{u, w} A ≫ F).app (op ⦋0⦌)),
        P (HomotopyCategory.mk x) := by
      rintro _ ⟨s, rfl⟩
      exact ⟨(PresheafAmbient.yoneda.{u, w} A).app (op ⦋0⦌) s, ⟨Iso.refl _⟩⟩
    have hEtop : E = ⊤ := hgen P hPgen hPstab
    have hES : SimplicialMap.IsEssentiallySurjective F := by
      constructor
      intro y
      have hy : HomotopyCategory.objEquiv y ∈ E.obj (op ⦋0⦌) := by
        rw [hEtop]
        trivial
      obtain ⟨X, ⟨iso⟩⟩ := (mem_fullSubcategory_obj_zero P _).1 hy
      exact ⟨HomotopyCategory.mk X, ⟨iso⟩⟩
    exact (SimplicialMap.isGeometricEquivalence_iff F).2 ⟨hFF, hES⟩

/-- **HTT Corollary 5.1.6.11** in Joyal's weak categorical equivalence predicate. -/
theorem categoricalEquivalences_presheafFunctor_iff (A : SSet.{u})
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (F : PresheafAmbient.presheaves.{u, w} A ⟶ C)
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F) :
    categoricalEquivalences F ↔
      SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, w} A ≫ F) ∧
      (∀ a : A _⦋0⦌, IsCompletelyCompact.{u}
        ((PresheafAmbient.yoneda.{u, w} A ≫ F).app (op ⦋0⦌) (ULift.up (ULift.up a)))) ∧
      MapGeneratesUnderSmallColimits.{u} (PresheafAmbient.yoneda.{u, w} A ≫ F) :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).symm.trans
    (isCategoricalEquivalence_presheafFunctor_iff A F hF)

private def lowerIso (X : SSet.{u + 1}) :
    PresheafAmbient.ambientLift.{u, 0}.obj X ≅ X :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.toIso) (fun _ ↦ rfl)

/-- **HTT Corollary 5.1.6.11** for the unlifted printed presheaf ∞-category `P(S)` with
target in universe `u + 1`. -/
theorem isCategoricalEquivalence_printedPresheafFunctor_iff (A : SSet.{u})
    {C : SSet.{u + 1}} [C.Quasicategory] (F : printedPresheaves A ⟶ C)
    (hF : PresheafUniversalProperty.PreservesSmallColimits F) :
    SimplicialMap.IsCategoricalEquivalence F ↔
      SimplicialMap.IsFullyFaithful (printedYonedaEmbedding A ≫ F) ∧
      (∀ a : A _⦋0⦌, IsCompletelyCompact.{u}
        ((printedYonedaEmbedding A ≫ F).app (op ⦋0⦌) (ULift.up a))) ∧
      MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding A ≫ F) := by
  let eP : PresheafAmbient.presheaves.{u, 0} A ≅ printedPresheaves A := lowerIso _
  let eA : PresheafAmbient.ambientLift.{u, 0}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj A := lowerIso _
  have heYon : PresheafAmbient.yoneda.{u, 0} A ≫ eP.hom = eA.hom ≫ printedYonedaEmbedding A := rfl
  let F' : PresheafAmbient.presheaves.{u, 0} A ⟶ C := eP.hom ≫ F
  have hF' : PresheafAmbient.PreservesSmallColimits.{u} F' := fun {K} _ q hq ↦ by
    have hq' : IsColimitDiagram (q ≫ eP.hom) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso eP.hom) q).2 hq
    exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc q eP.hom F)).mp
      (hF (q ≫ eP.hom) hq')
  have hMain := isCategoricalEquivalence_presheafFunctor_iff.{u, 0} A F' hF'
  have hLhs : SimplicialMap.IsCategoricalEquivalence F' ↔ SimplicialMap.IsCategoricalEquivalence F := by
    rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
      SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
    exact categoricalEquivalences.cancel_left_of_respectsIso eP.hom F
  have hComp : PresheafAmbient.yoneda.{u, 0} A ≫ F' = eA.hom ≫ (printedYonedaEmbedding A ≫ F) := by
    dsimp only [F']
    rw [← Category.assoc, heYon, Category.assoc]
  have h1 : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, 0} A ≫ F') ↔
      SimplicialMap.IsFullyFaithful (printedYonedaEmbedding A ≫ F) := by
    rw [hComp]
    exact (SimplicialMap.precomp_geometricEquivalence_iff eA.hom _
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso eA.hom))).1
  have h2 : (∀ a : A _⦋0⦌, IsCompletelyCompact.{u}
        ((PresheafAmbient.yoneda.{u, 0} A ≫ F').app (op ⦋0⦌) (ULift.up (ULift.up a)))) ↔
      (∀ a : A _⦋0⦌, IsCompletelyCompact.{u}
        ((printedYonedaEmbedding A ≫ F).app (op ⦋0⦌) (ULift.up a))) := Iff.rfl
  have h3 : MapGeneratesUnderSmallColimits.{u} (PresheafAmbient.yoneda.{u, 0} A ≫ F') ↔
      MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding A ≫ F) := by
    have hrange : Set.range ((PresheafAmbient.yoneda.{u, 0} A ≫ F').app (op ⦋0⦌)) =
        Set.range ((printedYonedaEmbedding A ≫ F).app (op ⦋0⦌)) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.down, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨ULift.up x, rfl⟩
    exact iff_of_eq (congrArg (GeneratesUnderSmallColimits.{u}) hrange)
  exact hLhs.symm.trans (hMain.trans (and_congr h1 (and_congr h2 h3)))

/-- **HTT Corollary 5.1.6.11** for `printedPresheaves` in Joyal's weak categorical
equivalence predicate. -/
theorem categoricalEquivalences_printedPresheafFunctor_iff (A : SSet.{u})
    {C : SSet.{u + 1}} [C.Quasicategory] (F : printedPresheaves A ⟶ C)
    (hF : PresheafUniversalProperty.PreservesSmallColimits F) :
    categoricalEquivalences F ↔
      SimplicialMap.IsFullyFaithful (printedYonedaEmbedding A ≫ F) ∧
      (∀ a : A _⦋0⦌, IsCompletelyCompact.{u}
        ((printedYonedaEmbedding A ≫ F).app (op ⦋0⦌) (ULift.up a))) ∧
      MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding A ≫ F) :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).symm.trans
    (isCategoricalEquivalence_printedPresheafFunctor_iff A F hF)

end
end
end HigherToposTheory
