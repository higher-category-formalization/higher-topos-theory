module

public import HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall

import all HigherToposTheory.Chapter1.SimplicialModelCriterion
import all HigherToposTheory.Chapter1.SimplicialQuillenAdjunctionCriterion
import all HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# Combinatorial Bousfield localizations

[HTT Proposition A.3.7.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=928),
April 2017, printed pp. 910–911. Both the small presentation and its uniqueness
use derived restriction in the original simplicial model category.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe w s v u

namespace HigherToposTheory

set_option linter.style.haveILetI false

noncomputable section

variable {C : Type u} [Category.{v} C]

/-- The two model structures have the same cofibrations, and every original weak
equivalence is a weak equivalence in the localization. -/
structure IsBousfieldLocalization (A B : ModelCategory C) : Prop where
  cofibrations_eq : @cofibrations C _ B.categoryWithCofibrations =
    @cofibrations C _ A.categoryWithCofibrations
  weakEquivalences_le : @weakEquivalences C _ A.categoryWithWeakEquivalences ≤
    @weakEquivalences C _ B.categoryWithWeakEquivalences

variable [EnrichedOrdinaryCategory SSet.{s} C] [A : ModelCategory C]
  (T : SimplicialTensorCotensor (C := C))

local notation "cof[" M "]" => @cofibrations C _ (@ModelCategory.categoryWithCofibrations C _ M)
local notation "we[" M "]" => @weakEquivalences C _ (@ModelCategory.categoryWithWeakEquivalences C _ M)
local notation "fib[" M "]" => @fibrations C _ (@ModelCategory.categoryWithFibrations C _ M)
local notation "triv[" M "]" => cof[M] ⊓ we[M]
local notation "Q[" M "]" => MorphismProperty.Q (we[M])

/-- The image of the given family in the original homotopy category. -/
def bousfieldGenerators (J : MorphismProperty C) :
    MorphismProperty (weakEquivalences C).Localization :=
  J.map (Q[A])

omit [EnrichedOrdinaryCategory SSet.{s} C] in
private theorem fibrations_le {B : ModelCategory C} (h : IsBousfieldLocalization A B) :
    fib[B] ≤ fib[A] := by
  have hA : (triv[A]).rlp = fib[A] := (by letI := A; exact trivialCofibrations_rlp C)
  have hB : (triv[B]).rlp = fib[B] := (by letI := B; exact trivialCofibrations_rlp C)
  rw [← hA, ← hB]
  exact antitone_rlp (by rw [h.cofibrations_eq]; exact inf_le_inf_left _ h.weakEquivalences_le)

namespace SimplicialTensorCotensor

omit A in
private theorem tensorSimplex_trivial
    (B : ModelCategory C) {X Y : C} (i : X ⟶ Y) (hc : letI : ModelCategory C := B; T.PushoutProductCofibration)
    (hi : triv[B] i) (hX : ∀ n, we[B] (T.simplexProjection X n))
    (hY : ∀ n, we[B] (T.simplexProjection Y n)) (n : ℕ) :
    triv[B] ((T.tensor.map i).app Δ[n]) := by
  letI := B
  let : Cofibration i := (cofibration_iff _).2 hi.1
  let : WeakEquivalence i := (weakEquivalence_iff _).2 hi.2
  let α := T.tensor.map i
  have w₀ : WeakEquivalence (α.app (Δ[0] : SSet.{s})) :=
    weakEquivalence_of_precomp_of_fac (T.tensorPointIso_inv_naturality i)
  let : WeakEquivalence (T.simplexProjection X n) := (weakEquivalence_iff _).2 (hX n)
  let : WeakEquivalence (T.simplexProjection Y n) := (weakEquivalence_iff _).2 (hY n)
  refine ⟨(cofibration_iff _).1 (T.cofibration_tensorObject hc _ i), ?_⟩
  exact (weakEquivalence_iff _).1
    (weakEquivalence_of_postcomp_of_fac
      (α.naturality (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{s}))).symm)

open SSet.relativeCellComplexOfMono in
omit A in
private theorem tensorSkeleton_trivial
    (B : ModelCategory C) {X Y : C} (i : X ⟶ Y) (hc : letI : ModelCategory C := B; T.PushoutProductCofibration)
    (hi : triv[B] i) (hX : ∀ n, we[B] (T.simplexProjection X n))
    (hY : ∀ n, we[B] (T.simplexProjection Y n)) (d : ℕ) (K : SSet.{s}) :
    triv[B] ((T.tensor.map i).app (skeletonOfMono (⊥ : K.Subcomplex).ι d)) := by
  letI := B
  let : Cofibration i := (cofibration_iff _).2 hi.1
  induction d generalizing K with
  | zero =>
    have he : skeletonOfMono (⊥ : K.Subcomplex).ι 0 = ⊥ :=
      (skeletonOfMono_zero _).trans (Subfunctor.range_ι _)
    have hX := (Subcomplex.isInitialBot (X := K)).isInitialObj (T.tensor.obj X) _
    have hY' := (Subcomplex.isInitialBot (X := K)).isInitialObj (T.tensor.obj Y) _
    let : IsIso ((T.tensor.map i).app ((⊥ : K.Subcomplex) : SSet.{s})) :=
      isIso_of_isInitial hX hY' _
    exact T.trivialCofibration_tensorIso i (Subcomplex.eqToIso he.symm)
      ((trivialCofibrations C).of_isIso _)
  | succ d ih =>
    let j := (⊥ : K.Subcomplex).ι
    let D : SSet.{s} := ∂Δ[d]
    have htop : skeletonOfMono (⊥ : D.Subcomplex).ι d = ⊤ := by
      apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ d).2
      intro r hr x _
      rw [skeletonOfMono_obj_eq_top _ hr]
      exact Set.mem_univ _
    have hD : trivialCofibrations C ((T.tensor.map i).app D) :=
      T.trivialCofibration_tensorIso i
        (Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso D) (ih D)
    apply T.trivialCofibration_attach hc i (isPushout j d).flip
    · exact T.trivialCofibration_tensorCoproduct i (fun _ : Cell j d ↦ D) (fun _ ↦ hD)
    · exact T.trivialCofibration_tensorCoproduct i (fun _ : Cell j d ↦ Δ[d])
        (fun _ ↦ T.tensorSimplex_trivial B i hc hi hX hY d)
    · exact ih K

open SSet.relativeCellComplexOfMono in
private theorem precomp_rlp_of_localized_trivialCofibration
    (hT : T.IsModelCompatible) {B : ModelCategory C} (h : IsBousfieldLocalization A B)
    {U V Z : C} (i : U ⟶ V) (hi : triv[B] i)
    (hX : letI : ModelCategory C := A; IsCofibrant U)
    (hY : letI : ModelCategory C := A; IsCofibrant V)
    (hZ : fib[B] (terminal.from Z)) :
    (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet.{s} i Z) := by
  have hproj (V : C) (hV : letI : ModelCategory C := A; IsCofibrant V) (n : ℕ) :
      we[B] (T.simplexProjection V n) := by
    letI := A
    letI := hV
    exact h.weakEquivalences_le _ ((weakEquivalence_iff _).1
      (T.weakEquivalence_simplexProjection hT V n))
  have hc : letI : ModelCategory C := B; T.PushoutProductCofibration := by
    intro U V K L j k hj hk
    rw [cofibration_iff] at hj ⊢
    have hj' : cof[A] j := h.cofibrations_eq ▸ hj
    have hPP : cof[A] (T.pushoutProduct j k) := by
      letI := A
      exact (cofibration_iff _).1 (hT.1 j k ((cofibration_iff _).2 hj') hk)
    exact h.cofibrations_eq.symm ▸ hPP
  letI := B
  let : Cofibration i := (cofibration_iff _).2 hi.1
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  let K : SSet.{s} := ∂Δ[n]
  have htop : skeletonOfMono (⊥ : K.Subcomplex).ι n = ⊤ := by
    apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
    intro r hr x _
    rw [skeletonOfMono_obj_eq_top _ hr]
    exact Set.mem_univ _
  have hK : trivialCofibrations C ((T.tensor.map i).app K) :=
    T.trivialCofibration_tensorIso i
      (Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso K)
      (T.tensorSkeleton_trivial B i hc hi (hproj U hX) (hproj V hY) n K)
  let j := (boundary.{s} n).ι
  let P := PushoutObjObj.ofHasPushout T.tensor i j
  let : ((eHomFunctor SSet.{s} C).obj (op U)).IsRightAdjoint :=
    (T.tensorHom.adj U).isRightAdjoint
  let : ((eHomFunctor SSet.{s} C).obj (op V)).IsRightAdjoint :=
    (T.tensorHom.adj V).isRightAdjoint
  let R := PullbackObjObj.ofIsTerminal (eHomFunctor SSet.{s} C) i (terminal.from Z)
    terminalIsTerminal
  exact (T.tensorHom.hasLiftingProperty_iff P R).1
    (hasLiftingProperty_of_wfs P.ι (terminal.from Z)
      (T.trivialCofibration_pushoutProduct_left hc i j hK
        (T.tensorSimplex_trivial B i hc hi (hproj U hX) (hproj V hY) n)) hZ)

end SimplicialTensorCotensor

variable (hT : T.IsModelCompatible)

/-- The local equivalences on the original underlying category, detected by
its derived mapping spaces. -/
@[expose] def bousfieldWeakEquivalences (J : MorphismProperty C) : MorphismProperty C :=
  fun _ _ i ↦ IsDerivedLocalEquivalence T hT (bousfieldGenerators J) ((Q[A]).map i)

/-- A fibrant representative is local exactly when it inverts the given maps
under the original derived restriction. -/
theorem isFibrantMappingLocal_bousfieldGenerators_iff (J : MorphismProperty C)
    (Z : C) [IsFibrant Z] :
    IsFibrantMappingLocal T hT (bousfieldGenerators J) Z ↔
      ∀ ⦃X Y : C⦄ (i : X ⟶ Y), J i →
        IsIso ((derivedMappingInto T hT Z).map ((Q[A]).map i).op) := by
  constructor
  · intro h X Y i hi
    exact h _ ((J.map_mem_map (Q[A]) i hi))
  · intro h X Y f hf
    change bousfieldGenerators J f.unop at hf
    obtain ⟨X', Y', i, hi, ⟨e⟩⟩ := hf
    let D := derivedMappingInto T hT Z
    let a := D.map e.hom.right.op
    let b := D.map e.hom.left.op
    let : IsIso a := D.map_isIso e.hom.right.op
    let : IsIso b := D.map_isIso e.hom.left.op
    have eq : a ≫ D.map ((Q[A]).map i).op = D.map f ≫ b := by
      dsimp only [a, b]
      simp only [← Functor.map_comp, ← op_comp]
      exact D.congr_map (congrArg Quiver.Hom.op e.hom.w.symm)
    exact (isIso_comp_right_iff (D.map f) b).1 (eq ▸
      (isIso_comp_left_iff a (D.map ((Q[A]).map i).op)).2 (h i hi))

private theorem isIso_derivedRestriction_of_weakEquivalence
    {B : ModelCategory C} (hB : IsBousfieldLocalization A B)
    {X Y Z : C} (i : X ⟶ Y) (hi : we[B] i)
    (hZ : fib[B] (terminal.from Z))
    (hZA : letI : ModelCategory C := A; IsFibrant Z) :
    letI : ModelCategory C := A
    letI : IsFibrant Z := hZA
    IsIso ((derivedMappingInto T hT Z).map ((Q[A]).map i).op) := by
  letI := A
  letI := hZA
  let a := CofibrantObject.HoCat.pResolutionObj X
  let d := factorizationData (cofibrations C) (trivialFibrations C) (a ≫ i)
  let : IsCofibrant d.Z := isCofibrant_of_cofibration d.i
  have ha := hB.weakEquivalences_le _ (mem_weakEquivalences a)
  have hp := hB.weakEquivalences_le _ (mem_weakEquivalences d.p)
  have hd : triv[B] d.i := by
    letI := B
    exact ⟨hB.cofibrations_eq.symm ▸ d.hi,
      (weakEquivalences C).of_postcomp _ _ hp
        (d.fac.symm ▸ (weakEquivalences C).comp_mem _ _ ha hi)⟩
  apply (isIso_derivedMappingInto_map_iff_of_replacement T hT i d.i a d.p d.fac Z).2
  exact (isIso_derivedMappingInto_map_iff_rlp T hT Z d.i).2
    (T.precomp_rlp_of_localized_trivialCofibration hT hB d.i hd inferInstance inferInstance hZ)

open LeanFormalizations.Quasicategories (endpointPair endpointInclusion) in
include T hT in
private theorem weakEquivalence_of_localized_precomp_rlp
    {B : ModelCategory C} (hB : IsBousfieldLocalization A B)
    {X Y : C} (i : X ⟶ Y)
    (h : ∀ Z : C, fib[B] (terminal.from Z) →
      (monomorphisms SSet.{s}).rlp (eHomWhiskerRight SSet.{s} i Z)) :
    we[B] i := by
  letI := B
  let X' := FibrantObject.HoCat.resolutionObj X
  let Y' := FibrantObject.HoCat.resolutionObj Y
  let a : X ⟶ X' := FibrantObject.HoCat.iResolutionObj X
  let b : Y ⟶ Y' := FibrantObject.HoCat.iResolutionObj Y
  let initialPoint := initial.to (Δ[0] : SSet.{s})
  let : HasLiftingProperty initialPoint (eHomWhiskerRight SSet.{s} i X') :=
    h X' (mem_fibrations _) initialPoint (by infer_instance)
  let sq : CommSq (initial.to _) initialPoint (eHomWhiskerRight SSet.{s} i X')
      (T.vertex X X' a) := ⟨initialIsInitial.hom_ext _ _⟩
  let r := (T.vertex Y X').symm sq.lift
  have hir : i ≫ r = a := by
    apply (T.vertex X X').injective
    rw [T.vertex_precomp, Equiv.apply_symm_apply]
    exact sq.fac_right
  let extend : CommSq (i ≫ b) a (terminal.from Y') (terminal.from X') :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let t := extend.lift
  have hat : a ≫ t = i ≫ b := extend.fac_left
  have he : i ≫ r ≫ t = i ≫ b := by rw [← Category.assoc, hir, hat]
  let f : Bool → (Y ⟶ Y') := fun k ↦ if k then b else r ≫ t
  let boundaryMap := SimplicialTensorCotensor.endpointMap (T.vertex Y Y' ∘ f)
  let pathBase := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{s}) ≫ T.vertex X Y' (i ≫ b)
  let : HasLiftingProperty endpointInclusion.{s} (eHomWhiskerRight SSet.{s} i Y') :=
    h Y' (mem_fibrations _) endpointInclusion inferInstance
  let homotopy : CommSq boundaryMap endpointInclusion
      (eHomWhiskerRight SSet.{s} i Y') pathBase := ⟨by
    apply SimplicialTensorCotensor.endpointPair_hom_ext
    intro k
    rw [SimplicialTensorCotensor.endpointPoint_endpointMap_assoc]
    change T.vertex Y Y' (f k) ≫ _ = _
    rw [← T.vertex_precomp]
    have hc : SimplicialTensorCotensor.endpointPoint k ≫ endpointInclusion ≫
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{s}) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simp only [pathBase, ← Category.assoc, hc, Category.id_comp]
    cases k
    · exact congrArg _ he
    · rfl⟩
  have hAeq : (Q[A]).map (r ≫ t) = (Q[A]).map b :=
    @SimplicialTensorCotensor.localized_eq_of_edge _ _ _ T A hT _ _ _ _ homotopy.lift
      (fun k ↦ by rw [homotopy.fac_left, SimplicialTensorCotensor.endpointPoint_endpointMap]; rfl)
  let Q := Q[B]
  have hInvert : (we[A]).IsInvertedBy Q :=
    fun _ _ g hg ↦ Localization.inverts _ _ g (hB.weakEquivalences_le g hg)
  let lift := Localization.lift Q hInvert (Q[A])
  let e := Localization.fac Q hInvert (Q[A])
  have hrt : Q.map (r ≫ t) = Q.map b := by
    apply (cancel_epi (e.hom.app Y)).1
    rw [← e.hom.naturality, ← e.hom.naturality]
    change lift.map ((Q[A]).map (r ≫ t)) ≫ e.hom.app Y' =
      lift.map ((Q[A]).map b) ≫ e.hom.app Y'
    rw [hAeq]
  apply (weakEquivalence_iff i).1
  apply (weakEquivalence_iff_localization_isIso i).2
  let : IsIso (Q.map a) := (weakEquivalence_iff_localization_isIso a).1 inferInstance
  let : IsIso (Q.map b) := (weakEquivalence_iff_localization_isIso b).1 inferInstance
  refine ⟨⟨Q.map r ≫ inv (Q.map a), ?_, ?_⟩⟩
  · rw [← Category.assoc, ← Functor.map_comp, hir, IsIso.hom_inv_id]
  · have hab : Q.map i ≫ Q.map b = Q.map a ≫ Q.map t := by
      rw [← Q.map_comp, ← Q.map_comp, hat]
    apply (cancel_mono (Q.map b)).1
    rw [Category.assoc, Category.assoc, hab, IsIso.inv_hom_id_assoc, ← Q.map_comp, hrt,
      Category.id_comp]

omit A [EnrichedOrdinaryCategory SSet.{s} C] in
private theorem le_trivialCofibrations_of_generators
    {B : ModelCategory C} {J : MorphismProperty C} (hJ : J.rlp = fib[B]) :
    J ≤ triv[B] := by
  have hh : (fib[B]).llp = triv[B] := by
    letI := B
    exact llp_eq_of_wfs (trivialCofibrations C) (fibrations C)
  rw [← hh, ← hJ]
  exact le_llp_rlp J

private theorem isFibrantMappingLocal_iff_localized_fibrant
    (hL : IsLeftProper C) {B : ModelCategory C} (hB : IsBousfieldLocalization A B)
    {J : MorphismProperty C} (hJ : J.rlp = fib[B]) (Z : C)
    (hZA : letI : ModelCategory C := A; IsFibrant Z) :
    letI : ModelCategory C := A
    letI : IsFibrant Z := hZA
    IsFibrantMappingLocal T hT (bousfieldGenerators J) Z ↔ fib[B] (terminal.from Z) := by
  letI := A
  letI := hZA
  have hgen := le_trivialCofibrations_of_generators hJ
  constructor
  · intro hZ
    rw [← hJ]
    intro X Y i hi
    let : Cofibration i := (cofibration_iff _).2 (hB.cofibrations_eq ▸ (hgen _ hi).1)
    have hEq : bousfieldWeakEquivalences T hT J i := fun V _ hV ↦
      (isFibrantMappingLocal_bousfieldGenerators_iff T hT J V).1 hV i hi
    have hLift :=
      (isDerivedLocalEquivalence_iff_mapping_trivialKanFibration
        T hT hL (bousfieldGenerators J) i).1 hEq Z hZ
    let a := initial.to (Δ[0] : SSet.{s})
    let : HasLiftingProperty a (eHomWhiskerRight SSet.{s} i Z) :=
      hLift a (by infer_instance)
    constructor
    intro f g sq
    let v := mappingVertexEquiv X Z f
    let r : CommSq (initial.to _) a (eHomWhiskerRight SSet.{s} i Z) v :=
      ⟨initialIsInitial.hom_ext _ _⟩
    refine ⟨⟨⟨(mappingVertexEquiv Y Z).symm r.lift, ?_, terminalIsTerminal.hom_ext _ _⟩⟩⟩
    apply (mappingVertexEquiv X Z).injective
    rw [mappingVertexEquiv_pre, Equiv.apply_symm_apply]
    exact r.fac_right
  · intro hZ
    apply (isFibrantMappingLocal_bousfieldGenerators_iff T hT J Z).2
    intro X Y i hi
    exact isIso_derivedRestriction_of_weakEquivalence T hT hB i (hgen _ hi).2 hZ hZA

/-- HTT A.3.7.4(1), given generators for the localized fibrations.
In the combinatorial case the generating trivial cofibrations form a small
family. The comparison uses the original model's mapping spaces. -/
theorem bousfieldWeakEquivalences_eq_of_generatingTrivialCofibrations
    (hL : IsLeftProper C) {B : ModelCategory C} (hB : IsBousfieldLocalization A B)
    {J : MorphismProperty C} (hJ : J.rlp = fib[B]) :
    letI : ModelCategory C := A
    bousfieldWeakEquivalences T hT J = we[B] := by
  letI := A
  ext X Y i
  constructor
  · intro hi
    let d := factorizationData (cofibrations C) (trivialFibrations C) i
    have hd : bousfieldWeakEquivalences T hT J d.i := by
      intro Z _ hZ
      let F := derivedMappingInto T hT Z
      haveI : IsIso ((Q[A]).map d.p) :=
        Localization.inverts _ _ d.p (mem_weakEquivalences _)
      haveI : IsIso (F.map ((Q[A]).map d.p).op) := F.map_isIso _
      apply (isIso_comp_left_iff (F.map ((Q[A]).map d.p).op) _).1
      rw [← F.map_comp, ← op_comp, ← Functor.map_comp, d.fac]
      exact hi Z hZ
    have hdi : we[B] d.i := by
      apply weakEquivalence_of_localized_precomp_rlp T hT hB
      intro Z hZ
      let : IsFibrant Z := (isFibrant_iff _).2 ((fibration_iff _).2 (fibrations_le hB _ hZ))
      exact (isDerivedLocalEquivalence_iff_mapping_trivialKanFibration
        T hT hL (bousfieldGenerators J) d.i).1 hd Z
        ((isFibrantMappingLocal_iff_localized_fibrant T hT hL hB hJ Z inferInstance).2 hZ)
    have hp := hB.weakEquivalences_le _ (mem_weakEquivalences d.p)
    letI := B
    exact d.fac ▸ (weakEquivalences C).comp_mem _ _ hdi hp
  · intro hi Z hZA hZ
    exact isIso_derivedRestriction_of_weakEquivalence T hT hB i hi
      ((isFibrantMappingLocal_iff_localized_fibrant T hT hL hB hJ Z hZA).1 hZ) hZA

/-- HTT A.3.7.4(1). The small generating trivial cofibrations supplied by
combinatoriality are original cofibrations and present the original model
localization. -/
theorem exists_small_bousfieldGenerators
    (hL : IsLeftProper C) {B : ModelCategory C} (hB : IsBousfieldLocalization A B)
    (hgen : ∃ J : MorphismProperty C, IsSmall.{w} J ∧ J.rlp = fib[B]) :
    letI : ModelCategory C := A
    ∃ J : MorphismProperty C, IsSmall.{w} J ∧ J ≤ cof[A] ∧
      bousfieldWeakEquivalences T hT J = we[B] ∧
      (cof[A] ⊓ bousfieldWeakEquivalences T hT J).rlp = fib[B] := by
  letI := A
  obtain ⟨J, hsmall, hJ⟩ := hgen
  have hf : (triv[B]).rlp = fib[B] := by letI := B; exact trivialCofibrations_rlp C
  have hw := bousfieldWeakEquivalences_eq_of_generatingTrivialCofibrations T hT hL hB hJ
  refine ⟨J, hsmall, ?_, hw, ?_⟩
  · intro X Y i hi
    have ht := le_trivialCofibrations_of_generators hJ i hi
    exact hB.cofibrations_eq ▸ ht.1
  · rw [← hB.cofibrations_eq, hw, hf]

/-- The local objects in the original homotopy category can be read on its
fibrant representatives. The two families give the same weak-equivalence
class exactly when they have the same local representatives. -/
theorem bousfieldWeakEquivalences_eq_iff (J K : MorphismProperty C) :
    bousfieldWeakEquivalences T hT J = bousfieldWeakEquivalences T hT K ↔
      ∀ (Z : C) [IsFibrant Z],
        IsFibrantMappingLocal T hT (bousfieldGenerators J) Z ↔
          IsFibrantMappingLocal T hT (bousfieldGenerators K) Z := by
  constructor
  · intro h Z _
    rw [isFibrantMappingLocal_bousfieldGenerators_iff, isFibrantMappingLocal_bousfieldGenerators_iff]
    have local_inverts (S : MorphismProperty C) {X Y : C} (i : X ⟶ Y) (hi : S i) :
        bousfieldWeakEquivalences T hT S i :=
      fun W _ hW ↦ (isFibrantMappingLocal_bousfieldGenerators_iff T hT S W).1 hW i hi
    exact ⟨fun hZ _ _ i hi ↦
      (show bousfieldWeakEquivalences T hT J i from h.symm ▸ local_inverts K i hi) Z
        ((isFibrantMappingLocal_bousfieldGenerators_iff T hT J Z).2 hZ),
      fun hZ _ _ i hi ↦
        (show bousfieldWeakEquivalences T hT K i from h ▸ local_inverts J i hi) Z
          ((isFibrantMappingLocal_bousfieldGenerators_iff T hT K Z).2 hZ)⟩
  · intro h
    ext X Y i
    exact ⟨fun hi Z _ hZ ↦ hi Z ((h Z).2 hZ), fun hi Z _ hZ ↦ hi Z ((h Z).1 hZ)⟩

/-- The replete class of local objects in the original homotopy category. -/
def bousfieldLocalObjects (J : MorphismProperty C) : ObjectProperty (we[A]).Localization :=
  fun X ↦ ∃ (Z : C) (_ : IsFibrant Z),
    Nonempty ((Q[A]).obj Z ≅ X) ∧ IsFibrantMappingLocal T hT (bousfieldGenerators J) Z

/-- Locality agrees with the derived mapping test on any fibrant representative. -/
theorem bousfieldLocalObjects_obj_iff (J : MorphismProperty C) (X : C) [IsFibrant X] :
    bousfieldLocalObjects T hT J ((Q[A]).obj X) ↔
      IsFibrantMappingLocal T hT (bousfieldGenerators J) X := by
  constructor
  · rintro ⟨Z, hZ, ⟨e⟩, hlocal⟩
    letI := hZ
    let Z' := CofibrantObject.HoCat.resolutionObj Z
    let p := CofibrantObject.HoCat.pResolutionObj Z
    letI : IsFibrant Z' := isFibrant_of_fibration p
    haveI : IsIso ((Q[A]).map p) := Localization.inverts _ _ p (mem_weakEquivalences p)
    let g := (Q[A]).map p ≫ e.hom
    haveI : IsIso g := by dsimp [g]; infer_instance
    obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (Q[A]) Z' X g
    haveI : WeakEquivalence f :=
      (weakEquivalence_iff_localization_isIso f).2 (hf.symm ▸ inferInstanceAs (IsIso g))
    exact (isFibrantMappingLocal_iff_of_weakEquivalence T hT _ f).1
      ((isFibrantMappingLocal_iff_of_weakEquivalence T hT _ p).2 hlocal)
  · exact fun h ↦ ⟨X, inferInstance, ⟨Iso.refl _⟩, h⟩

private theorem bousfieldLocalObjects_eq_iff (J K : MorphismProperty C) :
    bousfieldLocalObjects T hT J = bousfieldLocalObjects T hT K ↔
      ∀ (Z : C) [IsFibrant Z],
        IsFibrantMappingLocal T hT (bousfieldGenerators J) Z ↔
          IsFibrantMappingLocal T hT (bousfieldGenerators K) Z := by
  constructor
  · intro h Z _
    rw [← bousfieldLocalObjects_obj_iff T hT J, h, bousfieldLocalObjects_obj_iff]
  · intro h
    ext X
    exact ⟨fun ⟨Z, hZ, e, hl⟩ ↦ ⟨Z, hZ, e, (@h Z hZ).1 hl⟩,
      fun ⟨Z, hZ, e, hl⟩ ↦ ⟨Z, hZ, e, (@h Z hZ).2 hl⟩⟩

/-- HTT A.3.7.4(2). The two actual localizations have the same model classes
exactly when they have the same replete class of local objects in the original
homotopy category. -/
theorem bousfieldModelClasses_eq_iff {B₁ B₂ : ModelCategory C}
    (h₁ : IsBousfieldLocalization A B₁) (h₂ : IsBousfieldLocalization A B₂)
    (J K : MorphismProperty C)
    (hJ : letI : ModelCategory C := A; bousfieldWeakEquivalences T hT J = we[B₁])
    (hK : letI : ModelCategory C := A; bousfieldWeakEquivalences T hT K = we[B₂]) :
    (cof[B₁] = cof[B₂] ∧ we[B₁] = we[B₂] ∧ fib[B₁] = fib[B₂]) ↔
      letI : ModelCategory C := A
      bousfieldLocalObjects T hT J = bousfieldLocalObjects T hT K := by
  letI := A
  rw [bousfieldLocalObjects_eq_iff, ← bousfieldWeakEquivalences_eq_iff, hJ, hK]
  have hc := h₁.cofibrations_eq.trans h₂.cofibrations_eq.symm
  refine ⟨fun h ↦ h.2.1, fun hw ↦ ⟨hc, hw, ?_⟩⟩
  have hf₁ : (triv[B₁]).rlp = fib[B₁] := by letI := B₁; exact trivialCofibrations_rlp C
  have hf₂ : (triv[B₂]).rlp = fib[B₂] := by letI := B₂; exact trivialCofibrations_rlp C
  rw [← hf₁, ← hf₂, hc, hw]

end

end HigherToposTheory
