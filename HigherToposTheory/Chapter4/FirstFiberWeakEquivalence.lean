/-
The relative simplex test adapts the skeletal induction in
LeanFormalizations/Quasicategories/KanSimplexCriterion.lean at
add9228c0df77a23adcc9653d123929c556bdde1 and the relative gluing in
HigherToposTheory/Chapter4/BifibrationProjectionSmooth.lean.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter4.ArbitraryBaseFirstFiber
public import HigherToposTheory.Chapter2.CoherentDiagramColimits
import all HigherToposTheory.Chapter4.ArbitraryBaseFirstFiber
import HigherToposTheory.Chapter4.BifibrationProjectionSmooth
import LeanFormalizations.Quasicategories.KanCoproductGluing
import LeanFormalizations.Quasicategories.KanSequentialGluing
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.WeaklyContractibleJoinGluing
import HigherToposTheory.Chapter4.CategoricalIntervals
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import LeanFormalizations.Quasicategories.SubdivisionQuotientDeformation
import LeanFormalizations.Quasicategories.SimplicialLeftAdjointMonomorphisms
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial
import all LeanFormalizations.Quasicategories.JoinExtensions
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import HigherToposTheory.Chapter4.CofinalPointedColimits
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation
import LeanFormalizations.Quasicategories.StraighteningInnerAnodyne
import LeanFormalizations.Quasicategories.PointUndercategoryLeftFibration
import LeanFormalizations.Quasicategories.CofinalSmoothBaseChange
import all HigherToposTheory.Chapter2.CoherentFirstFiberComparison
import HigherToposTheory.Chapter4.NecklaceNormalForm
import all HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.KanSimplexCriterion
import all LeanFormalizations.Quasicategories.RelativeMappingSpacePullbacks
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import all LeanFormalizations.Quasicategories.RightMappingSpaces
import HigherToposTheory.Chapter2.RightMappingStraighteningWeakEquivalences
import LeanFormalizations.Quasicategories.StraighteningPointIso
import LeanFormalizations.Quasicategories.FibrationDuality
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.Quasicategories.CofinalProperBaseChange

/-!
# The first-fiber comparison for right fibrations

[HTT Proposition 2.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=105)
states that the canonical map from the Q-realization of a strict vertex fiber
to the straightening value is a weak homotopy equivalence.

Over a quasicategory, the proof uses the actual pullback along the point
undercategory. Each simplex in this pullback specifies two cones glued along
the simplex, one ending at the apex of the original relative right cone.
The comparison of their marked coherent Homs is tested on relative simplices
and then at their last vertices. The point test is the original right mapping
space comparison in the opposite quasicategory, proved independently in the
Book by the HHR necklace argument. The point undercategory identity and the
collapse of the left cone identify the original first-fiber map. The existing
right-fibration extension transports the result to every simplicial base.
-/

section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory
noncomputable section

variable {S : SSet.{u}} {F G : Over S ⥤ SSet.{u}}
  [PreservesColimitsOfSize.{u,u} F] [PreservesColimitsOfSize.{u,u} G] [F.PreservesMonomorphisms] [G.PreservesMonomorphisms]
  (η : F ⟶ G)

private abbrev stageDiagram {J : Type w} [SmallCategory J] {D : J ⥤ SSet.{u}}
    (c : Cocone D) (v : c.pt ⟶ S) : J ⥤ Over S :=
  Over.lift D (c.ι ≫ (Functor.const J).map v)

private def stageCocone {J : Type w} [SmallCategory J] {D : J ⥤ SSet.{u}}
    (c : Cocone D) (v : c.pt ⟶ S) : Cocone (stageDiagram c v) where
  pt := Over.mk v
  ι.app j := Over.homMk (c.ι.app j)
  ι.naturality j k f := Over.OverMorphism.ext (by
    change D.map f ≫ c.ι.app k = c.ι.app j
    exact c.w f)

omit [F.PreservesMonomorphisms] [G.PreservesMonomorphisms] in
private theorem kanTestOver_coproduct {I : Type u} (K : I → SSet.{u}) (v : (∐ K) ⟶ S)
    (h : ∀ i, IsIso (toKanHomotopyCategory.map (η.app (Over.mk (Sigma.ι K i ≫ v))))) :
    IsIso (toKanHomotopyCategory.map (η.app (Over.mk v))) := by
  let c := stageCocone (Cofan.mk (∐ K) (Sigma.ι K)) v
  have hc : IsColimit c := isColimitOfReflects (Over.forget S) (coproductIsCoproduct K)
  exact isIso_toKanHomotopyCategory_map_of_isColimit_discrete
    (isColimitOfPreserves F hc) (isColimitOfPreserves G hc) (Functor.whiskerLeft _ η)
    (η.app (Over.mk v)) (fun i ↦ η.naturality (c.ι.app i)) (fun i ↦ h i.as)

private abbrev emptyInclusion (K : SSet.{u}) : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K :=
  Subcomplex.ι ⊥

open SSet.relativeCellComplexOfMono in
private theorem kanTestOver_skeleton
    (h : ∀ (n : ℕ) (v : (Δ[n] : SSet.{u}) ⟶ S), IsIso (toKanHomotopyCategory.map (η.app (Over.mk v))))
    (n : ℕ) {K : SSet.{u}} (v : K ⟶ S) :
    IsIso (toKanHomotopyCategory.map (η.app (Over.mk ((skeletonOfMono (emptyInclusion K) n).ι ≫ v)))) := by
  induction n generalizing K with
  | zero =>
    have e := Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex K).isoBot.symm
    let A := Over.mk ((skeletonOfMono (emptyInclusion K) 0).ι ≫ v)
    have hA : IsInitial A := IsInitial.ofUniqueHom
      (fun B ↦ Over.homMk (e.to B.left) (e.hom_ext _ _))
      (fun B f ↦ Over.OverMorphism.ext (e.hom_ext _ _))
    let : IsIso (η.app A) := isIso_of_isInitial (hA.isInitialObj F) (hA.isInitialObj G) _
    exact inferInstanceAs (IsIso (toKanHomotopyCategory.map (η.app A)))
  | succ n ih =>
    let D := (∂Δ[n] : SSet.{u})
    have ht : skeletonOfMono (emptyInclusion D) n = ⊤ := by
      apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
      intro d hd a _
      rw [skeletonOfMono_obj_eq_top _ hd]
      exact Set.mem_univ a
    let e := Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso D
    have hD (δ : D ⟶ S) : IsIso (toKanHomotopyCategory.map (η.app (Over.mk δ))) := by
      have he : e.hom ≫ δ = (skeletonOfMono (emptyInclusion D) n).ι ≫ δ := by
        dsimp only [e]
        rw [Iso.trans_hom, Subcomplex.eqToIso_hom, Subcomplex.topIso_hom, Subcomplex.homOfLE_ι]
      let iso : Over.mk ((skeletonOfMono (emptyInclusion D) n).ι ≫ δ) ≅ Over.mk δ := Over.isoMk e he
      rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (F.map iso.hom)),
        ← Functor.map_comp, η.naturality, Functor.map_comp, isIso_comp_right_iff]
      exact ih δ
    let k := emptyInclusion K
    let y := (skeletonOfMono k n).ι ≫ v
    let z := (skeletonOfMono k (n + 1)).ι ≫ v
    let b := b k n ≫ z
    let a := l k n ≫ b
    let hpo := isPushout k n
    have hr : r k n ≫ z = y := by
      dsimp only [z, y]
      rw [← Category.assoc]
      rfl
    have ht' : t k n ≫ y = a := by
      rw [← hr, ← Category.assoc, hpo.w]
      simp only [a, b, Category.assoc]
    let tOver : Over.mk a ⟶ Over.mk y := Over.homMk (t k n) ht'
    let lOver : Over.mk a ⟶ Over.mk b := Over.homMk (l k n)
    let bOver : Over.mk b ⟶ Over.mk z := Over.homMk (relativeCellComplexOfMono.b k n)
    let rOver : Over.mk y ⟶ Over.mk z := Over.homMk (r k n) hr
    let : Mono (l k n) := inferInstanceAs (Mono (Limits.Sigma.map _))
    let : Mono lOver := Over.mono_of_mono_left _
    have hPushout : IsPushout lOver tOver bOver rOver :=
      IsPushout.of_map_of_faithful (Over.forget S) hpo.flip
    exact isIso_toKanHomotopyCategory_map_of_isPushout (F.map_isPushout hPushout) (G.map_isPushout hPushout)
      (η.app _) (η.app _) (η.app _) (η.app _)
      (η.naturality _) (η.naturality _) (η.naturality _) (η.naturality _)
      (kanTestOver_coproduct η (fun _ : Cell k n ↦ D) a (fun _ ↦ hD _))
      (kanTestOver_coproduct η (fun _ : Cell k n ↦ (Δ[n] : SSet.{u})) b (fun _ ↦ h n _)) (ih v)

/-- A natural transformation between two colimit- and monomorphism-preserving functors
from a simplicial slice is inverted by Kan replacement if this holds on each simplex over the base. -/
theorem isIso_toKanHomotopyCategory_map_of_overSimplex_tests
    (h : ∀ (n : ℕ) (v : (Δ[n] : SSet.{u}) ⟶ S), IsIso (toKanHomotopyCategory.map (η.app (Over.mk v))))
    (P : Over S) : IsIso (toKanHomotopyCategory.map (η.app P)) := by
  let := preservesSmallestColimits_of_preservesColimits F
  let := preservesSmallestColimits_of_preservesColimits G
  let K := P.left
  let R := SSet.relativeCellComplex K
  let c := stageCocone (Cocone.mk K R.incl) P.hom
  have hc : IsColimit c := isColimitOfReflects (Over.forget S) R.isColimit
  have h0 := isIso_toKanHomotopyCategory_map_of_isColimit_sequence (isColimitOfPreserves F hc)
    (isColimitOfPreserves G hc) (Functor.whiskerLeft _ η) (η.app (Over.mk P.hom))
    (fun n ↦ η.naturality (c.ι.app n))
    (fun n ↦ kanTestOver_skeleton η h n P.hom)
  let eP : Over.mk P.hom ≅ P := Over.isoMk (Iso.refl _) (Category.id_comp _)
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (F.map eP.hom)),
    ← Functor.map_comp, η.naturality, Functor.map_comp, isIso_comp_right_iff]
  exact h0

end
end HigherToposTheory

end

section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory
noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "R" => coherentRealization
local notation "v" => coherentRealizationObjectsIso

/-- Attach a left and a right cone along their common simplex. -/
abbrev twoConeProbe (K : SSet.{u}) : SSet.{u} :=
  pushout (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) K) (LeanFormalizations.Quasicategories.simplicialJoinInl K (Δ[0] : SSet.{u}))

abbrev twoConeProbeInl (K : SSet.{u}) : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ twoConeProbe K := pushout.inl _ _
abbrev twoConeProbeInr (K : SSet.{u}) : LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u}) ⟶ twoConeProbe K := pushout.inr _ _

abbrev twoConeProbeSource (K : SSet.{u}) : (Δ[0] : SSet.{u}) ⟶ twoConeProbe K :=
  LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ twoConeProbeInl K

abbrev twoConeProbeTarget (K : SSet.{u}) : (Δ[0] : SSet.{u}) ⟶ twoConeProbe K :=
  LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ twoConeProbeInr K

/-- A face or degeneracy acts on the whole shared simplex. -/
def twoConeProbeMap {K L : SSet.{u}} (f : K ⟶ L) : twoConeProbe K ⟶ twoConeProbe L :=
  pushout.desc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f) ≫ twoConeProbeInl L)
    (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ twoConeProbeInr L) (by
      rw [← Category.assoc, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc, Category.assoc, pushout.condition])

@[reassoc]
theorem twoConeProbeInl_map {K L : SSet.{u}} (f : K ⟶ L) :
    twoConeProbeInl K ≫ twoConeProbeMap f =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f) ≫ twoConeProbeInl L := pushout.inl_desc _ _ _

@[reassoc]
theorem twoConeProbeInr_map {K L : SSet.{u}} (f : K ⟶ L) :
    twoConeProbeInr K ≫ twoConeProbeMap f =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ twoConeProbeInr L := pushout.inr_desc _ _ _

@[reassoc]
theorem twoConeProbeSource_map {K L : SSet.{u}} (f : K ⟶ L) :
    twoConeProbeSource K ≫ twoConeProbeMap f = twoConeProbeSource L := by
  rw [Category.assoc, twoConeProbeInl_map, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]

@[reassoc]
theorem twoConeProbeTarget_map {K L : SSet.{u}} (f : K ⟶ L) :
    twoConeProbeTarget K ≫ twoConeProbeMap f = twoConeProbeTarget L := by
  rw [Category.assoc, twoConeProbeInr_map, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]

private theorem twoConeProbeMap_id (K : SSet.{u}) : twoConeProbeMap (𝟙 K) = 𝟙 _ := by
  apply pushout.hom_ext
  · rw [twoConeProbeInl_map, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  · rw [twoConeProbeInr_map, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

private theorem twoConeProbeMap_comp {K L M : SSet.{u}} (f : K ⟶ L) (g : L ⟶ M) :
    twoConeProbeMap f ≫ twoConeProbeMap g = twoConeProbeMap (f ≫ g) := by
  apply pushout.hom_ext
  · rw [twoConeProbeInl_map_assoc, twoConeProbeInl_map, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, twoConeProbeInl_map]
  · rw [twoConeProbeInr_map_assoc, twoConeProbeInr_map, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, twoConeProbeInr_map]

abbrev twoConeSourceVertex (K : SSet.{u}) : (twoConeProbe K) _⦋0⦌ := SSet.yonedaEquiv (twoConeProbeSource K)
abbrev twoConeTargetVertex (K : SSet.{u}) : (twoConeProbe K) _⦋0⦌ := SSet.yonedaEquiv (twoConeProbeTarget K)

private theorem twoConeProbeMap_source {K L : SSet.{u}} (f : K ⟶ L) :
    (twoConeProbeMap f).app (op ⦋0⦌) (twoConeSourceVertex K) = twoConeSourceVertex L := by
  rw [← SSet.yonedaEquiv_comp, twoConeProbeSource_map]

private theorem twoConeProbeMap_target {K L : SSet.{u}} (f : K ⟶ L) :
    (twoConeProbeMap f).app (op ⦋0⦌) (twoConeTargetVertex K) = twoConeTargetVertex L := by
  rw [← SSet.yonedaEquiv_comp, twoConeProbeTarget_map]

/-- The cosimplicial weight uses the actual coherent Homs of the glued probes. -/
def twoConeCoherentWeight : CosimplicialObject SSet.{u} where
  obj d := realizedHom R v (twoConeSourceVertex (stdSimplex.obj d)) (twoConeTargetVertex (stdSimplex.obj d))
  map f := realizedHomMap R v (twoConeProbeMap (stdSimplex.map f))
    (twoConeProbeMap_source _) (twoConeProbeMap_target _)
  map_id d := realizedHomMap_id R v (by rw [SSet.stdSimplex.{u}.map_id, twoConeProbeMap_id]) _ _
  map_comp f g := (realizedHomMap_comp R v (by rw [SSet.stdSimplex.{u}.map_comp, twoConeProbeMap_comp]) _ _ _ _ _ _).symm

abbrev twoConeRealization : SSet.{u} ⥤ SSet.{u} := SSet.stdSimplex.{u}.leftKanExtension twoConeCoherentWeight

/-- Collapse the left cone to its initial vertex. The right cone is the original
collapsed-cone presentation of the Q-weight. -/
def twoConeProbeCollapse (K : SSet.{u}) : twoConeProbe K ⟶ rightMappingCone K :=
  pushout.desc (SSet.stdSimplex.isTerminalObj₀.from _ ≫ rightMappingConeSource K)
    (pushout.inl _ _) (by
      rw [← Category.assoc, pushout.condition]
      exact congrArg (· ≫ rightMappingConeSource K) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

private theorem twoConeProbeCollapse_source (K : SSet.{u}) :
    twoConeProbeSource K ≫ twoConeProbeCollapse K = rightMappingConeSource K := by
  rw [Category.assoc, twoConeProbeCollapse, pushout.inl_desc, ← Category.assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]

private theorem twoConeProbeCollapse_target (K : SSet.{u}) :
    twoConeProbeTarget K ≫ twoConeProbeCollapse K = rightMappingConeTarget K := by
  rw [Category.assoc, twoConeProbeCollapse, pushout.inr_desc]

private theorem twoConeProbeCollapse_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    twoConeProbeMap f ≫ twoConeProbeCollapse L = twoConeProbeCollapse K ≫ rightMappingConeMap f := by
  apply pushout.hom_ext
  · have h (T : SSet.{u}) : twoConeProbeInl T ≫ twoConeProbeCollapse T =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ rightMappingConeSource T := pushout.inl_desc _ _ _
    change twoConeProbeInl K ≫ (twoConeProbeMap f ≫ twoConeProbeCollapse L) = _
    rw [twoConeProbeInl_map_assoc, h, ← Category.assoc (twoConeProbeInl K), h, Category.assoc,
      rightMappingConeSource_map, ← Category.assoc]
    exact congrArg (· ≫ rightMappingConeSource L) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · have h (T : SSet.{u}) : twoConeProbeInr T ≫ twoConeProbeCollapse T =
        pushout.inl _ _ := pushout.inr_desc _ _ _
    change twoConeProbeInr K ≫ (twoConeProbeMap f ≫ twoConeProbeCollapse L) = _
    rw [twoConeProbeInr_map_assoc, h, ← Category.assoc (twoConeProbeInr K), h, rightMappingCone_inl_map]

private theorem twoConeProbeCollapse_source_vertex (d : SimplexCategory) :
    (twoConeProbeCollapse (stdSimplex.{u}.obj d)).app (op ⦋0⦌) (twoConeSourceVertex (stdSimplex.obj d)) =
      source d := by
  rw [← SSet.yonedaEquiv_comp, twoConeProbeCollapse_source]
  rfl

private theorem twoConeProbeCollapse_target_vertex (d : SimplexCategory) :
    (twoConeProbeCollapse (stdSimplex.{u}.obj d)).app (op ⦋0⦌) (twoConeTargetVertex (stdSimplex.obj d)) =
      target d := by
  rw [← SSet.yonedaEquiv_comp, twoConeProbeCollapse_target]
  rfl

/-- The collapse of the left cone gives a natural map to the actual Q-weight. -/
def twoConeWeightToRightMappingWeight : twoConeCoherentWeight.{u} ⟶ rightMappingCoherentWeight R v where
  app d := realizedHomMap R v (twoConeProbeCollapse (stdSimplex.obj d))
    (twoConeProbeCollapse_source_vertex d) (twoConeProbeCollapse_target_vertex d)
  naturality c d f := by
    have h := twoConeProbeCollapse_naturality (stdSimplex.{u}.map f)
    calc
      _ = realizedHomMap R v (twoConeProbeCollapse (stdSimplex.obj c) ≫ rightMappingConeMap (stdSimplex.map f))
          ((NatTrans.comp_app_apply _ _ _ _).trans ((congrArg ((rightMappingConeMap (stdSimplex.map f)).app
            (op ⦋0⦌)) (twoConeProbeCollapse_source_vertex c)).trans (map_source f)))
          ((NatTrans.comp_app_apply _ _ _ _).trans ((congrArg ((rightMappingConeMap (stdSimplex.map f)).app
            (op ⦋0⦌)) (twoConeProbeCollapse_target_vertex c)).trans (map_target f))) :=
          realizedHomMap_comp R v h (twoConeProbeMap_source _) (twoConeProbeMap_target _)
            (twoConeProbeCollapse_source_vertex _) (twoConeProbeCollapse_target_vertex _) _ _
      _ = _ := (realizedHomMap_comp R v rfl
        (twoConeProbeCollapse_source_vertex _) (twoConeProbeCollapse_target_vertex _)
        (map_source f) (map_target f) _ _).symm

/-- The collapse acts on the left Kan extensions of the two weights. -/
def twoConeRealizationToRightMappingRealization :
    twoConeRealization.{u} ⟶ LeanFormalizations.Quasicategories.rightMappingRealization R v :=
  twoConeRealization.descOfIsLeftKanExtension (SSet.stdSimplex.{u}.leftKanExtensionUnit twoConeCoherentWeight)
    _ (twoConeWeightToRightMappingWeight ≫ SSet.stdSimplex.{u}.leftKanExtensionUnit (rightMappingCoherentWeight R v))


private theorem twoConeRealizationToRightMappingRealization_ι {d : SimplexCategory} :
    (stdSimplex.{u}.leftKanExtensionUnit twoConeCoherentWeight).app d ≫
      twoConeRealizationToRightMappingRealization.app (stdSimplex.obj d) =
    twoConeWeightToRightMappingWeight.app d ≫
      (rightMappingRealizationStdSimplexIso R v).inv.app d :=
  twoConeRealization.descOfIsLeftKanExtension_fac_app _ _ _ d

section ProbeInterval

local notation "J" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "jL" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "jR" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "JM" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor

private def twoConeProbeToJoin (K : SSet.{u}) : twoConeProbe K ⟶ J (J (Δ[0] : SSet.{u}) K) Δ[0] :=
  pushout.desc (jL _ _) ((JM).map (jR (Δ[0] : SSet.{u}) K ×ₘ 𝟙 (Δ[0] : SSet.{u})))
    (by rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality])

@[reassoc]
private theorem twoConeProbeToJoin_inl (K : SSet.{u}) :
    twoConeProbeInl K ≫ twoConeProbeToJoin K = jL _ _ := pushout.inl_desc _ _ _

@[reassoc]
private theorem twoConeProbeToJoin_inr (K : SSet.{u}) :
    twoConeProbeInr K ≫ twoConeProbeToJoin K = (JM).map (jR (Δ[0] : SSet.{u}) K ×ₘ 𝟙 (Δ[0] : SSet.{u})) :=
  pushout.inr_desc _ _ _


private def twoConeJoinStdIso (n : ℕ) : J (J (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})) (Δ[0] : SSet.{u}) ≅ Δ[((0 + n + 1) + 0 + 1)] :=
  (JM).mapIso ((simplicialJoinStdIso 0 n).prod (Iso.refl (Δ[0] : SSet.{u}))) ≪≫ simplicialJoinStdIso (0 + n + 1) 0

private theorem twoConeProbeToJoin_std_source (n : ℕ) :
    twoConeProbeSource (Δ[n] : SSet.{u}) ≫ twoConeProbeToJoin Δ[n] ≫ (twoConeJoinStdIso n).hom =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  change (jL _ _ ≫ twoConeProbeInl _) ≫ _ ≫ _ = _
  rw [Category.assoc, twoConeProbeToJoin_inl_assoc, twoConeJoinStdIso, Iso.trans_hom]
  simp only [CategoryTheory.Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← Category.assoc (jL (J (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})) (Δ[0] : SSet.{u})),
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
  erw [simplicialJoinStdIso_inl, ← Category.assoc (jL (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u})), simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  rw [← SSet.stdSimplex.{u}.map_comp, SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
  apply stdSimplex.ext
  intro i
  change ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌ ≫ AugmentedSimplexCategory.inl' ⦋0 + n + 1⦌ ⦋0⦌).toOrderHom i) = 0
  apply Fin.ext
  change ((AugmentedSimplexCategory.inl' ⦋0 + n + 1⦌ ⦋0⦌).toOrderHom
    ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌).toOrderHom i)).val = 0
  simp only [AugmentedSimplexCategory.inl'_eval]
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)

private theorem twoConeProbeToJoin_std_target (n : ℕ) :
    twoConeProbeTarget (Δ[n] : SSet.{u}) ≫ twoConeProbeToJoin Δ[n] ≫ (twoConeJoinStdIso n).hom =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last ((0 + n + 1) + 0 + 1))) := by
  change (jR _ _ ≫ twoConeProbeInr _) ≫ _ ≫ _ = _
  rw [Category.assoc, twoConeProbeToJoin_inr_assoc, ← Category.assoc (jR _ _),
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
    twoConeJoinStdIso, Iso.trans_hom]
  simp only [CategoryTheory.Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
  erw [simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i
  rfl

/-- The actual marked Hom of each glued probe is weakly contractible. -/
theorem isWeaklyContractible_twoConeCoherentWeight (n : ℕ) :
    IsWeaklyContractible (twoConeCoherentWeight.{u}.obj ⦋n⦌) := by
  let f := twoConeProbeToJoin (Δ[n] : SSet.{u}) ≫ (twoConeJoinStdIso n).hom
  have hglue : innerAnodyneExtensions (twoConeProbeToJoin (Δ[n] : SSet.{u})) := by
    have e : twoConeProbeToJoin (Δ[n] : SSet.{u}) = simplicialJoinGluingMap (Δ[0] : SSet.{u}) Δ[n] Δ[0] := by
      apply pushout.hom_ext
      · exact (twoConeProbeToJoin_inl Δ[n]).trans (simplicialJoinGluingMap_inl Δ[0] Δ[n] Δ[0]).symm
      · exact (twoConeProbeToJoin_inr Δ[n]).trans (simplicialJoinGluingMap_inr Δ[0] Δ[n] Δ[0]).symm
    rw [e]
    exact innerAnodyneExtensions_simplicialJoinGluingMap _ _ _ (isWeaklyContractible_stdSimplex _)
  have hf : innerAnodyneExtensions f := innerAnodyneExtensions.comp_mem _ _ hglue
    (innerAnodyneExtensions.of_isIso _)
  have hs : f.app (op ⦋0⦌) (twoConeSourceVertex (Δ[n] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 := by
    rw [← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (twoConeProbeSource _ ≫ twoConeProbeToJoin _ ≫ _) = _
    rw [twoConeProbeToJoin_std_source, SSet.yonedaEquiv_const]
  have ht : f.app (op ⦋0⦌) (twoConeTargetVertex (Δ[n] : SSet.{u})) =
      stdSimplex.obj₀Equiv.symm (Fin.last ((0 + n + 1) + 0 + 1)) := by
    rw [← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (twoConeProbeTarget _ ≫ twoConeProbeToJoin _ ≫ _) = _
    rw [twoConeProbeToJoin_std_target, SSet.yonedaEquiv_const]
  exact (IsCategoricalInterval.of_innerAnodyneExtensions_stdSimplex hf (Fin.zero_le _) hs ht).isWeaklyContractible_realizedHom

end ProbeInterval


private def twoConeWeightProjection : twoConeCoherentWeight.{u} ⟶ stdSimplex.{u} :=
  twoConeWeightToRightMappingWeight ≫ rightMappingCoherentWeightProjection
    coherentRealizationObjectsIso coherentRealizationStdSimplexIso coherentRightMapping_preserves

/-- The natural projection through the actual Q-weight to the indexing simplex. -/
def twoConeRealizationProjection : twoConeRealization.{u} ⟶ 𝟭 SSet.{u} :=
  simplicialWeightRealizationProjection twoConeWeightProjection

private theorem isIso_map_twoConeWeightProjection (n : ℕ) :
    IsIso (toKanHomotopyCategory.map (twoConeWeightProjection.{u}.app ⦋n⦌)) := by
  let J := twoConeCoherentWeight.{u}.obj ⦋n⦌
  let f := twoConeWeightProjection.{u}.app ⦋n⦌
  let t := SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  let : IsIso (toKanHomotopyCategory.map t) :=
    (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 (isWeaklyContractible_stdSimplex _)
  have e : f ≫ t = SSet.stdSimplex.isTerminalObj₀.from J := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map t) := by
    rw [← CategoryTheory.Functor.map_comp, e]
    exact (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 (isWeaklyContractible_twoConeCoherentWeight n)
  exact IsIso.of_isIso_comp_right (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map t)

/-- The realization of the genuine glued cones projects by a weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_twoConeRealizationProjection (X : SSet.{u}) :
    simplicialGeometricWeakEquivalences (twoConeRealizationProjection.app X) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (isIso_map_simplicialWeightRealizationProjection twoConeWeightProjection isIso_map_twoConeWeightProjection X)

/-- The probe realization carries monomorphisms to monomorphisms. -/
theorem preservesMonomorphisms_twoConeRealization : twoConeRealization.{u}.PreservesMonomorphisms :=
  preservesMonomorphisms_of_projection
    (LeanFormalizations.CompleteSegalSpaces.simplicialWeightsYonedaAdjunction twoConeCoherentWeight)
    twoConeRealizationProjection


private theorem twoConeRealizationToRightMappingRealization_projection :
    twoConeRealizationToRightMappingRealization.{u} ≫
      rightMappingRealizationProjection coherentRealizationObjectsIso
        coherentRealizationStdSimplexIso coherentRightMapping_preserves = twoConeRealizationProjection := by
  refine twoConeRealization.{u}.hom_ext_of_isLeftKanExtension
    (stdSimplex.{u}.leftKanExtensionUnit twoConeCoherentWeight) _ _ ?_
  apply NatTrans.ext
  funext d
  change (stdSimplex.{u}.leftKanExtensionUnit twoConeCoherentWeight).app d ≫
    (twoConeRealizationToRightMappingRealization.app _ ≫ _) = _
  rw [← Category.assoc, twoConeRealizationToRightMappingRealization_ι, Category.assoc]
  exact (congrArg (twoConeWeightToRightMappingWeight.app d ≫ ·)
      (simplicialWeightRealizationProjection_simplex _ d)).trans
    (simplicialWeightRealizationProjection_simplex twoConeWeightProjection d).symm

/-- Collapsing the left cone changes the realization by a weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_twoConeRealizationToRightMappingRealization
    (T : SSet.{u}) :
    simplicialGeometricWeakEquivalences (twoConeRealizationToRightMappingRealization.app T) := by
  let a := twoConeRealizationToRightMappingRealization.app T
  let b := (rightMappingRealizationProjection coherentRealizationObjectsIso
    coherentRealizationStdSimplexIso coherentRightMapping_preserves).app T
  have : IsIso (toKanHomotopyCategory.map b) :=
    isIso_map_rightMappingRealizationProjection coherentRealizationObjectsIso
      coherentRealizationStdSimplexIso coherentRightMapping_preserves T
  have h : a ≫ b = twoConeRealizationProjection.app T :=
    congrArg (fun f ↦ f.app T) twoConeRealizationToRightMappingRealization_projection
  have : IsIso (toKanHomotopyCategory.map a ≫ toKanHomotopyCategory.map b) := by
    rw [← CategoryTheory.Functor.map_comp, h]
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_twoConeRealizationProjection T)
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map a) (toKanHomotopyCategory.map b))

section

variable {X C : SSet.{u}} (p : X ⟶ C) (s : C _⦋0⦌)

abbrev pointUndercategoryPullback : SSet.{u} :=
  pullback p (joinExtensionsProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))

private abbrev universalLeftCone : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj (pointUndercategoryPullback p s) ⟶
    Under.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C) :=
  ((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv _ _).symm
    (pullback.snd p (joinExtensionsProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)))

private theorem universalLeftCone_base :
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (pointUndercategoryPullback p s) ≫ (universalLeftCone p s).right =
      pullback.fst p (joinExtensionsProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)) ≫ p := by
  refine (simplicialJoinUnderLeft_homEquiv_projection (universalLeftCone p s)).symm.trans ?_
  change (((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv _ _)
    (universalLeftCone p s)) ≫ joinExtensionsProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C) = _
  rw [universalLeftCone, Equiv.apply_symm_apply, pullback.condition]

set_option maxHeartbeats 800000 in
/-- The actual pair of cones attached to a point-undercategory lift, mapped into
 the original relative right cone. -/
def undercategoryToRelativeCone : twoConeProbe (pointUndercategoryPullback p s) ⟶ relativeRightCone p :=
  pushout.desc ((universalLeftCone p s).right ≫ Straightening.base p)
    (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (pullback.fst p (joinExtensionsProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      Straightening.cone p) (by
      rw [← Category.assoc, universalLeftCone_base, Category.assoc]
      let f := pullback.fst p (joinExtensionsProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))
      change f ≫ p ≫ Straightening.base p =
        LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Straightening.cone p
      have h := LeanFormalizations.Quasicategories.simplicialJoinInl_naturality f (𝟙 (Δ[0] : SSet.{u}))
      exact (congrArg (f ≫ ·) (pushout.condition (f := LeanFormalizations.Quasicategories.simplicialJoinInl X (Δ[0] : SSet.{u})) (g := p))).symm.trans
        (by simpa only [Category.assoc] using congrArg (· ≫ Straightening.cone p) h.symm))

private theorem undercategoryToRelativeCone_source :
    twoConeProbeSource (pointUndercategoryPullback p s) ≫ undercategoryToRelativeCone p s =
      SSet.const s ≫ Straightening.base p := by
  rw [Category.assoc, undercategoryToRelativeCone, pushout.inl_desc, ← Category.assoc]
  exact congrArg (· ≫ Straightening.base p) (Under.w (universalLeftCone p s))

private theorem undercategoryToRelativeCone_target :
    twoConeProbeTarget (pointUndercategoryPullback p s) ≫ undercategoryToRelativeCone p s =
      LeanFormalizations.Quasicategories.simplicialJoinInr X (Δ[0] : SSet.{u}) ≫ Straightening.cone p := by
  rw [Category.assoc, undercategoryToRelativeCone, pushout.inr_desc, ← Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]

abbrev undercategoryComparisonProbe {d : SimplexCategory}
    (a : stdSimplex.obj d ⟶ pointUndercategoryPullback p s) :
    twoConeProbe (stdSimplex.obj d) ⟶ relativeRightCone p :=
  twoConeProbeMap a ≫ undercategoryToRelativeCone p s

private theorem undercategoryComparisonProbe_source {d : SimplexCategory}
    (a : stdSimplex.obj d ⟶ pointUndercategoryPullback p s) :
    (undercategoryComparisonProbe p s a).app (op ⦋0⦌) (twoConeSourceVertex (stdSimplex.obj d)) =
      Straightening.atBase p s := by
  rw [← SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv ((twoConeProbeSource _ ≫ twoConeProbeMap a) ≫ undercategoryToRelativeCone p s) = _
  rw [twoConeProbeSource_map, undercategoryToRelativeCone_source, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem undercategoryComparisonProbe_target {d : SimplexCategory}
    (a : stdSimplex.obj d ⟶ pointUndercategoryPullback p s) :
    (undercategoryComparisonProbe p s a).app (op ⦋0⦌) (twoConeTargetVertex (stdSimplex.obj d)) =
      Straightening.apex p := by
  rw [← SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv ((twoConeProbeTarget _ ≫ twoConeProbeMap a) ≫ undercategoryToRelativeCone p s) = _
  rw [twoConeProbeTarget_map, undercategoryToRelativeCone_target]

/-- Each actual pair of cones gives the specified map on the marked coherent Hom. -/
def undercategoryComparisonSimplex {d : SimplexCategory}
    (a : stdSimplex.obj d ⟶ pointUndercategoryPullback p s) :
    twoConeCoherentWeight.obj d ⟶ realizedHom R v (Straightening.atBase p s) (Straightening.apex p) :=
  realizedHomMap R v (undercategoryComparisonProbe p s a) (undercategoryComparisonProbe_source p s a)
    (undercategoryComparisonProbe_target p s a)

/-- The comparison of each pair of cones commutes with every simplex operator. -/
theorem undercategoryComparisonSimplex_restrict {c d : SimplexCategory} (f : c ⟶ d)
    (a : stdSimplex.obj d ⟶ pointUndercategoryPullback p s) :
    twoConeCoherentWeight.map f ≫ undercategoryComparisonSimplex p s a =
      undercategoryComparisonSimplex p s (stdSimplex.map f ≫ a) :=
  realizedHomMap_comp R v (by simp only [undercategoryComparisonProbe, ← Category.assoc,
    twoConeProbeMap_comp]) (twoConeProbeMap_source _) (twoConeProbeMap_target _) _ _ _ _

private def undercategoryComparisonCocone :
    Cocone (CostructuredArrow.proj stdSimplex (pointUndercategoryPullback p s) ⋙ twoConeCoherentWeight) where
  pt := realizedHom R v (Straightening.atBase p s) (Straightening.apex p)
  ι :=
    { app := fun a ↦ undercategoryComparisonSimplex p s a.hom
      naturality := fun a b f ↦ by
        change twoConeCoherentWeight.map f.left ≫ undercategoryComparisonSimplex p s b.hom =
          undercategoryComparisonSimplex p s a.hom ≫ 𝟙 _
        rw [undercategoryComparisonSimplex_restrict, CostructuredArrow.w f, Category.comp_id] }

/-- The comparison from the realization of the actual point-undercategory pullback into
 the marked coherent Hom of the original right cone. -/
def undercategoryComparison : twoConeRealization.obj (pointUndercategoryPullback p s) ⟶
    realizedHom R v (Straightening.atBase p s) (Straightening.apex p) :=
  (SSet.stdSimplex.{u}.leftKanExtensionObjIsoColimit twoConeCoherentWeight (pointUndercategoryPullback p s)).hom ≫
    colimit.desc _ (undercategoryComparisonCocone p s)

@[reassoc]
theorem undercategoryComparison_ι {d : SimplexCategory}
    (a : stdSimplex.obj d ⟶ pointUndercategoryPullback p s) :
    (SSet.stdSimplex.{u}.leftKanExtensionUnit twoConeCoherentWeight).app d ≫ twoConeRealization.map a ≫
      undercategoryComparison p s = undercategoryComparisonSimplex p s a := by
  let A : CostructuredArrow SSet.stdSimplex.{u} (pointUndercategoryPullback p s) := CostructuredArrow.mk a
  exact (SSet.stdSimplex.{u}.ι_leftKanExtensionObjIsoColimit_hom_assoc twoConeCoherentWeight
    (pointUndercategoryPullback p s) A (colimit.desc _ (undercategoryComparisonCocone p s))).trans
    (colimit.ι_desc (undercategoryComparisonCocone p s) A)


/-- The pullback of the identity vertex of the point undercategory. -/
def strictFiberInclusionInUndercategoryPullback :
    pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C) ⟶ pointUndercategoryPullback p s :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const (pointUndercategoryIdentity s))
    (by rw [Category.assoc, pointUndercategoryIdentity_comp_projection, pullback.condition])

private theorem identityUndercategoryLeftCone :
    (((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv (Δ[0] : SSet.{u})
      (Under.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))).symm
      (SSet.const (pointUndercategoryIdentity s) : (Δ[0] : SSet.{u}) ⟶ _)).right =
      (SSet.const s : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C) := by
  let adj := simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})
  let c : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const (pointUndercategoryIdentity s)
  let f := (adj.homEquiv _ (Under.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))).symm c
  change f.right = _
  have h := simplicialJoinUnderLeft_homEquiv_app_right f (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  change (((adj.homEquiv _ _) f).app _ (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right = _ at h
  dsimp only [f] at h
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    at h
  change (SSet.yonedaEquiv (SSet.const (pointUndercategoryIdentity s) : (Δ[0] : SSet.{u}) ⟶ _)).right = f.right at h
  rw [SSet.yonedaEquiv_const] at h
  rw [← h]
  unfold pointUndercategoryIdentity
  rfl

private theorem universalLeftCone_strict_probe {d : SimplexCategory}
    (a : stdSimplex.obj d ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)) :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (a ≫ strictFiberInclusionInUndercategoryPullback p s)) ≫
      (universalLeftCone p s).right = SSet.const s := by
  let adj := simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})
  let f := a ≫ strictFiberInclusionInUndercategoryPullback p s
  let b := a ≫ pullback.snd p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)
  let j : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const (pointUndercategoryIdentity s)
  let U := Under.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)
  let pr : pointUndercategoryPullback p s ⟶ (joinExtensionsArrow (Δ[0] : SSet.{u}) ⋙ Arrow.leftFunc).obj U :=
    pullback.snd p (joinExtensionsProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))
  have h : f ≫ pr = b ≫ j := by
    change a ≫ strictFiberInclusionInUndercategoryPullback p s ≫ pr = _
    rw [strictFiberInclusionInUndercategoryPullback, pullback.lift_snd, Category.assoc]
  have hn := congrArg Under.Hom.right (adj.homEquiv_naturality_left_symm (Y := U) f pr)
  have hn' := congrArg Under.Hom.right (adj.homEquiv_naturality_left_symm (Y := U) b j)
  change _ = _ ≫ (universalLeftCone p s).right at hn
  have he := congrArg (fun g ↦ ((adj.homEquiv _ (Under.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))).symm g).right) h
  refine hn.symm.trans (he.trans (hn'.trans ?_))
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ b) ≫
    (((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv (Δ[0] : SSet.{u})
      (Under.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))).symm
      (SSet.const (pointUndercategoryIdentity s) : (Δ[0] : SSet.{u}) ⟶ _)).right = _
  rw [identityUndercategoryLeftCone, SSet.comp_const]

/-- On a strict fiber the left cone is constant. The resulting marked probe is the
actual Q-weight probe used by the original first-fiber comparison. -/
theorem undercategoryComparisonProbe_strictFiber {d : SimplexCategory}
    (a : stdSimplex.obj d ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)) :
    undercategoryComparisonProbe p s (a ≫ strictFiberInclusionInUndercategoryPullback p s) =
      twoConeProbeCollapse (stdSimplex.obj d) ≫
        LeanFormalizations.Quasicategories.rightMappingMarkedMap (Straightening.atBase p s) (Straightening.apex p) (a ≫ Straightening.fiberLift p s) := by
  let g := a ≫ strictFiberInclusionInUndercategoryPullback p s
  let m := LeanFormalizations.Quasicategories.rightMappingMarkedMap (Straightening.atBase p s) (Straightening.apex p) (a ≫ Straightening.fiberLift p s)
  have hmark : rightMappingConeSource (stdSimplex.{u}.obj d) ≫ m = SSet.const (Straightening.atBase p s) :=
    (LeanFormalizations.Quasicategories.rightMappingSpaceConeEquiv _ _ _ (a ≫ Straightening.fiberLift p s)).property.1
  apply pushout.hom_ext
  · change twoConeProbeInl _ ≫ (twoConeProbeMap g ≫ undercategoryToRelativeCone p s) =
      twoConeProbeInl _ ≫ twoConeProbeCollapse _ ≫ m
    rw [twoConeProbeInl_map_assoc, undercategoryToRelativeCone, pushout.inl_desc, ← Category.assoc,
      universalLeftCone_strict_probe p s a]
    have h : twoConeProbeInl (stdSimplex.{u}.obj d) ≫ twoConeProbeCollapse _ =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ rightMappingConeSource _ := pushout.inl_desc _ _ _
    rw [← Category.assoc (twoConeProbeInl _), h, Category.assoc, hmark, SSet.comp_const, SSet.const_comp]
    rfl
  · change twoConeProbeInr _ ≫ (twoConeProbeMap g ≫ undercategoryToRelativeCone p s) =
      twoConeProbeInr _ ≫ twoConeProbeCollapse _ ≫ m
    rw [twoConeProbeInr_map_assoc, undercategoryToRelativeCone, pushout.inr_desc, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
    have hf : g ≫ pullback.fst p (joinExtensionsProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)) =
        a ≫ pullback.fst p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C) := by
      dsimp only [g]
      rw [Category.assoc, strictFiberInclusionInUndercategoryPullback, pullback.lift_fst]
    have h : twoConeProbeInr (stdSimplex.{u}.obj d) ≫ twoConeProbeCollapse _ =
        pushout.inl _ _ := pushout.inr_desc _ _ _
    rw [hf, ← Category.assoc (twoConeProbeInr _), h]
    exact (Straightening.fiberLift_marked p s a).symm


/-- On the strict fiber the global comparison is precisely the original first-fiber map
after changing the source weight by collapsing the left cone. -/
theorem undercategoryComparison_strictFiber :
    twoConeRealization.map (strictFiberInclusionInUndercategoryPullback p s) ≫
      undercategoryComparison p s =
    twoConeRealizationToRightMappingRealization.app _ ≫ Straightening.fiberToStraightening R v p s := by
  let F := pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)
  let e := stdSimplex.{u}.leftKanExtensionObjIsoColimit twoConeCoherentWeight F
  apply (cancel_epi e.inv).mp
  apply colimit.hom_ext
  intro a
  dsimp only [e, F]
  rw [CategoryTheory.Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc,
    CategoryTheory.Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc,
    ← CategoryTheory.Functor.map_comp_assoc, undercategoryComparison_ι,
    twoConeRealizationToRightMappingRealization.naturality_assoc, ← Category.assoc,
    twoConeRealizationToRightMappingRealization_ι, Category.assoc,
    Straightening.fiberToStraightening_generator]
  exact (realizedHomMap_comp R v (undercategoryComparisonProbe_strictFiber p s a.hom).symm
    (twoConeProbeCollapse_source_vertex a.left) (twoConeProbeCollapse_target_vertex a.left)
    (LeanFormalizations.Quasicategories.rightMappingMarkedMap_source _ _ _)
    (LeanFormalizations.Quasicategories.rightMappingMarkedMap_target _ _ _)
    (undercategoryComparisonProbe_source p s _) (undercategoryComparisonProbe_target p s _)).symm

end

section Naturality

variable {C : SSet.{u}} (s : C _⦋0⦌)

local notation "A(" s ")" => joinExtensionsProjection (SSet.const (X := Δ[0]) s)
local notation "J" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor

/-- The indexing object of the comparison, functorially in the map to the base. -/
abbrev pointUndercategoryPullbackFunctor :
    Over C ⥤ SSet.{u} := Over.pullback A(s) ⋙ Over.forget _

private theorem undercategoryToRelativeCone_naturality {P Q : Over C} (f : P ⟶ Q) :
    twoConeProbeMap ((pointUndercategoryPullbackFunctor s).map f) ≫ undercategoryToRelativeCone Q.hom s =
      undercategoryToRelativeCone P.hom s ≫ Straightening.relativeRightConeMap f.left (Over.w f) := by
  let h : pointUndercategoryPullback P.hom s ⟶ pointUndercategoryPullback Q.hom s :=
    (pointUndercategoryPullbackFunctor s).map f
  change twoConeProbeMap h ≫ _ = _
  have hf : h ≫ pullback.fst Q.hom A(s) = pullback.fst P.hom A(s) ≫ f.left :=
    pullback.lift_fst _ _ _
  have hs : h ≫ pullback.snd Q.hom A(s) = pullback.snd P.hom A(s) :=
    pullback.lift_snd _ _ _
  have he : (J).map ((𝟙 (Δ[0] : SSet.{u})) ×ₘ h) ≫ (universalLeftCone Q.hom s).right =
      (universalLeftCone P.hom s).right := by
    let adj := simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})
    let U := Under.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)
    let pr : pointUndercategoryPullback Q.hom s ⟶ (joinExtensionsArrow (Δ[0] : SSet.{u}) ⋙ Arrow.leftFunc).obj U :=
      pullback.snd Q.hom A(s)
    have hn := congrArg Under.Hom.right (adj.homEquiv_naturality_left_symm (Y := U) h pr)
    change _ = (J).map (𝟙 (Δ[0] : SSet.{u}) ×ₘ h) ≫ (universalLeftCone Q.hom s).right at hn
    refine hn.symm.trans ?_
    exact congrArg (fun g ↦ ((adj.homEquiv _ U).symm g).right) hs
  have hl (T : Over C) : twoConeProbeInl _ ≫ undercategoryToRelativeCone T.hom s =
      (universalLeftCone T.hom s).right ≫ Straightening.base T.hom := pushout.inl_desc _ _ _
  have hr (T : Over C) : twoConeProbeInr _ ≫ undercategoryToRelativeCone T.hom s =
      (J).map (pullback.fst T.hom A(s) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Straightening.cone T.hom :=
    pushout.inr_desc _ _ _
  apply pushout.hom_ext
  · change twoConeProbeInl _ ≫ (twoConeProbeMap h ≫ _) = _
    rw [twoConeProbeInl_map_assoc, hl Q, ← Category.assoc (twoConeProbeInl _), hl P, Category.assoc,
      Straightening.base_map, ← Category.assoc, he]
  · change twoConeProbeInr _ ≫ (twoConeProbeMap h ≫ _) = _
    rw [twoConeProbeInr_map_assoc, hr Q, ← Category.assoc (twoConeProbeInr _), hr P, Category.assoc,
      Straightening.cone_map, ← Category.assoc, ← (J).map_comp, prod_comp, Category.id_comp, hf,
      ← Category.assoc, ← (J).map_comp, prod_comp, Category.id_comp]

/-- The target as a functor on the slice, using the actual relative cones. -/
def twoConeStraighteningValueFunctor : Over C ⥤ SSet.{u} where
  obj P := realizedHom R v (Straightening.atBase P.hom s) (Straightening.apex P.hom)
  map f := Straightening.straighteningValueMap R v s f.left (Over.w f)
  map_id P := Straightening.straighteningValueMap_id R v s P.hom
  map_comp f g := (Straightening.straighteningValueMap_comp R v s f.left (Over.w f) g.left
    (Over.w g)).symm

/-- The marked comparison is natural in every slice morphism, with its actual
induced map on the original relative cone. -/
theorem undercategoryComparison_naturality {P Q : Over C} (f : P ⟶ Q) :
    twoConeRealization.map ((pointUndercategoryPullbackFunctor s).map f) ≫
      undercategoryComparison Q.hom s =
    undercategoryComparison P.hom s ≫ (twoConeStraighteningValueFunctor s).map f := by
  let E := pointUndercategoryPullback P.hom s
  let e := stdSimplex.{u}.leftKanExtensionObjIsoColimit twoConeCoherentWeight E
  apply (cancel_epi e.inv).mp
  apply colimit.hom_ext
  intro a
  dsimp only [e, E]
  rw [CategoryTheory.Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc,
    CategoryTheory.Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc,
    ← CategoryTheory.Functor.map_comp_assoc, undercategoryComparison_ι, undercategoryComparison_ι_assoc]
  symm
  refine realizedHomMap_comp R v ?_ (undercategoryComparisonProbe_source P.hom s a.hom)
    (undercategoryComparisonProbe_target P.hom s a.hom)
    (Straightening.map_atBase s f.left (Over.w f)) (Straightening.map_apex f.left (Over.w f))
    (undercategoryComparisonProbe_source Q.hom s _) (undercategoryComparisonProbe_target Q.hom s _)
  dsimp only [undercategoryComparisonProbe]
  rw [Category.assoc, ← undercategoryToRelativeCone_naturality, ← Category.assoc, twoConeProbeMap_comp]

/-- Naturality of the global marked comparison as a transformation on the slice. -/
def sliceUndercategoryComparison :
    pointUndercategoryPullbackFunctor s ⋙ twoConeRealization ⟶ twoConeStraighteningValueFunctor s where
  app P := undercategoryComparison P.hom s
  naturality _ _ f := undercategoryComparison_naturality s f

theorem preservesColimits_pointUndercategoryPullbackFunctor :
    PreservesColimits (pointUndercategoryPullbackFunctor s) := by
  let : (Over.pullback A(s)).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint A(s)
  infer_instance

theorem preservesMonomorphisms_pointUndercategoryPullbackFunctor :
    (pointUndercategoryPullbackFunctor s).PreservesMonomorphisms := by
  infer_instance

end Naturality

end
end HigherToposTheory

end

section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

set_option maxHeartbeats 800000

universe u

namespace HigherToposTheory
noncomputable section

/-- Pullback along a left fibration takes a cofinal change of the base to a geometric
weak equivalence. -/
theorem geometric_leftFibration_pullbackMap_of_cofinal {E C : SSet.{u}} (q : E ⟶ C)
    (hq : leftFibrations q) {P Q : Over C} (f : P ⟶ Q) (hf : IsCofinal f.left) :
    simplicialGeometricWeakEquivalences ((Over.pullback q).map f).left := by
  let r := pullback.fst Q.hom q
  have hr : leftFibrations r := leftFibrations.of_isPullback (IsPullback.of_hasPullback Q.hom q).flip hq
  exact simplicialGeometricWeakEquivalences_of_isCofinal
    (hf.of_isPullback_isSmooth (isPullback_overPullbackMap q f).flip
      (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations r).2 hr)))

/-- The last-vertex inclusion used to test a map over a base on a representable. -/
def overLastVertex {C : SSet.{u}} {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C) :
    Over.mk (SSet.const (SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≫ σ)) :
      (Δ[0] : SSet.{u}) ⟶ C) ⟶ Over.mk σ :=
  Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))) (by
    change SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≫ σ = SSet.const _
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const])

theorem geometric_pointUndercategoryPullback_map_overLastVertex {C : SSet.{u}} [C.Quasicategory]
    (s : C _⦋0⦌) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C) :
    simplicialGeometricWeakEquivalences
      ((Over.pullback (joinExtensionsProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))).map
        (overLastVertex σ)).left :=
  geometric_leftFibration_pullbackMap_of_cofinal _ (leftFibrations_joinExtensionsProjection_point _)
    (overLastVertex σ) (isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      (rightAnodyneExtensions_stdSimplex_lastVertex n)))

theorem geometric_straighteningValueMap_overLastVertex {C : SSet.{u}}
    (s : C _⦋0⦌) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C) :
    simplicialGeometricWeakEquivalences
      (Straightening.straighteningValueMap coherentRealization coherentRealizationObjectsIso s
        (overLastVertex σ).left (Over.w (overLastVertex σ))) := by
  let f := overLastVertex σ
  have h := Straightening.innerAnodyneExtensions_relativeRightConeMap f.left (Over.w f)
    (rightAnodyneExtensions_stdSimplex_lastVertex n)
  let a := Straightening.map_atBase s f.left (Over.w f)
  let b := Straightening.map_apex f.left (Over.w f)
  change simplicialGeometricWeakEquivalences (realizedHomMap coherentRealization
    coherentRealizationObjectsIso (Straightening.relativeRightConeMap f.left (Over.w f)) a b)
  exact geometricWeakEquivalence_markedHomMap h a b

end
end HigherToposTheory

end

section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "R" => coherentRealization
local notation "v" => coherentRealizationObjectsIso

variable {C : SSet.{u}} (s : C _⦋0⦌)

private theorem coherentRelativeConeIdentityIso_natural {P Q : Over C} (f : P ⟶ Q) :
    coherentRelativeConeMap f.left (Over.w f) (𝟙 ((R).obj C)) ≫ (coherentRelativeConeIdentityIso Q.hom).hom =
      (coherentRelativeConeIdentityIso P.hom).hom ≫ (R).map (Straightening.relativeRightConeMap f.left (Over.w f)) := by
  apply pushout.hom_ext
  · change joinLeg P.hom (𝟙 ((R).obj C)) ≫ (_ ≫ _) =
      joinLeg P.hom (𝟙 ((R).obj C)) ≫ (_ ≫ _)
    rw [← Category.assoc, coherentRelativeConeMap_coneLeg, Category.assoc,
      coherentRelativeConeIdentityIso_joinLeg, ← Category.assoc (joinLeg P.hom _),
      coherentRelativeConeIdentityIso_joinLeg, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp]
    exact congrArg (R).map (Straightening.cone_map f.left (Over.w f)).symm
  · change coherentRelativeConeBase P.hom (𝟙 ((R).obj C)) ≫ (_ ≫ _) =
      coherentRelativeConeBase P.hom (𝟙 ((R).obj C)) ≫ (_ ≫ _)
    rw [← Category.assoc, coherentRelativeConeMap_base, coherentRelativeConeIdentityIso_base,
      ← Category.assoc, coherentRelativeConeIdentityIso_base, ← CategoryTheory.Functor.map_comp]
    exact congrArg (R).map (Straightening.base_map f.left (Over.w f)).symm

private abbrev identityLabelStraightening (C : SSet.{u}) :=
  coherentStraighteningFunctor (𝟙 ((R).obj C))

private abbrev actualValueFunctor {C : SSet.{u}} (s : C _⦋0⦌) :=
  SimplicialPresheafDiagram.valueFunctor (coherentUnstraighteningLabel (𝟙 ((R).obj C)) s)

/-- The actual relative-cone Hom agrees naturally with evaluation of straightening. -/
def coherentStraighteningEvaluationIso : identityLabelStraightening C ⋙ actualValueFunctor s ≅ twoConeStraighteningValueFunctor s :=
  NatIso.ofComponents (fun P ↦ by
    let j := homMap (coherentRelativeConeIdentityIso P.hom).hom
      (coherentRelativeConeIdentityIso_label P.hom s) (coherentRelativeConeIdentityIso_apex P.hom)
    let : IsIso j := CoherentWeight.isIso_homMap_iso (coherentRelativeConeIdentityIso P.hom) _ _
    exact asIso j) (fun {P Q} f ↦ by
      change SimplicialPresheafDiagram.component ((identityLabelStraightening C).map f) _ ≫
          homMap (coherentRelativeConeIdentityIso Q.hom).hom
            (coherentRelativeConeIdentityIso_label Q.hom s) (coherentRelativeConeIdentityIso_apex Q.hom) =
        homMap (coherentRelativeConeIdentityIso P.hom).hom
          (coherentRelativeConeIdentityIso_label P.hom s) (coherentRelativeConeIdentityIso_apex P.hom) ≫
          Straightening.straighteningValueMap R v s _ _
      rw [coherentStraighteningFunctor_map_component]
      let k := Straightening.relativeRightConeMap f.left (Over.w f)
      have ha := (vertex_map R v k (Straightening.atBase P.hom s)).trans
        (congrArg (vertex R v) (Straightening.map_atBase s f.left (Over.w f)))
      have hb := (vertex_map R v k (Straightening.apex P.hom)).trans
        (congrArg (vertex R v) (Straightening.map_apex f.left (Over.w f)))
      have hc := (congrArg ((R).map k).obj (coherentRelativeConeIdentityIso_label P.hom s)).trans ha
      have hd := (congrArg ((R).map k).obj (coherentRelativeConeIdentityIso_apex P.hom)).trans hb
      exact (homMap_comp (coherentRelativeConeIdentityIso_natural f) _ _
        (coherentRelativeConeIdentityIso_label Q.hom s)
        (coherentRelativeConeIdentityIso_apex Q.hom) hc hd).trans
        (homMap_comp rfl (coherentRelativeConeIdentityIso_label P.hom s)
          (coherentRelativeConeIdentityIso_apex P.hom) ha hb hc hd).symm)

theorem preservesColimitsOfSize_twoConeStraighteningValueFunctor :
    PreservesColimitsOfSize.{u,u} (twoConeStraighteningValueFunctor s) := by
  let : (identityLabelStraightening C).IsLeftAdjoint := ⟨_, ⟨coherentStraighteningAdjunction (𝟙 ((R).obj C))⟩⟩
  let : PreservesColimitsOfSize.{u,u} (actualValueFunctor s) :=
    ⟨fun {_} [_] ↦ SimplicialPresheafDiagram.preservesColimitsOfShape_valueFunctor _⟩
  exact ⟨fun {_} [_] ↦ preservesColimitsOfShape_of_natIso (coherentStraighteningEvaluationIso s)⟩

private theorem mono_markedHomMap_of_mono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f]
    {a b : X _⦋0⦌} {s t : Y _⦋0⦌} (hs : f.app (op ⦋0⦌) a = s) (ht : f.app (op ⦋0⦌) b = t) :
    Mono (realizedHomMap R v f hs ht) := by
  subst s
  subst t
  exact mono_realizedHomMap_of_mono f a b

theorem preservesMonomorphisms_twoConeStraighteningValueFunctor :
    (twoConeStraighteningValueFunctor s).PreservesMonomorphisms where
  preserves f := by
    intro i
    let : Mono (Straightening.relativeRightConeMap f.left (Over.w f)) :=
      mono_relativeRightConeMap f.left (Over.w f)
    exact mono_markedHomMap_of_mono (Straightening.relativeRightConeMap f.left (Over.w f))
      (Straightening.map_atBase s f.left (Over.w f)) (Straightening.map_apex f.left (Over.w f))

end
end HigherToposTheory

end

section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "R" => coherentRealization
local notation "v" => coherentRealizationObjectsIso

section Reversal

local notation "O" => SSet.opFunctor
local notation "std" => SSet.stdSimplex
local notation "J" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "JM" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor
local notation "jL" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "jR" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "τ" => SSet.stdSimplex.isTerminalObj₀.from
local notation "oIso" => SSet.stdSimplex.opIso
local notation "rv" => SimplexCategory.rev

private theorem opProbePushout (K : SSet.{u}) :
    IsPushout ((O).map (jR (Δ[0] : SSet.{u}) K)) ((O).map (jL K (Δ[0] : SSet.{u})))
      ((O).map (twoConeProbeInl K)) ((O).map (twoConeProbeInr K)) := by
  let : PreservesColimits SSet.opFunctor.{u} := SSet.opEquivalence.toAdjunction.leftAdjoint_preservesColimits
  exact (O).map_isPushout (IsPushout.of_hasPushout _ _)

private def reverseProbeLeftLeg (d : SimplexCategory) : (J (Δ[0] : SSet.{u}) ((std).obj d)).op ⟶ J ((std).obj d) (Δ[0] : SSet.{u}) :=
  (simplicialJoinOpIso (Δ[0] : SSet.{u}) ((std).obj d)).hom ≫ (JM).map ((oIso d).hom ×ₘ (oIso ⦋0⦌).hom)

@[reassoc]
private theorem reverseProbeLeftLeg_inner (d : SimplexCategory) :
    (O).map (jR (Δ[0] : SSet.{u}) ((std).obj d)) ≫ reverseProbeLeftLeg d = (oIso d).hom ≫ jL ((std).obj d) (Δ[0] : SSet.{u}) := by
  rw [reverseProbeLeftLeg, ← Category.assoc, simplicialJoinOpIso_inr,
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]

@[reassoc]
private theorem reverseProbeLeftLeg_outer (d : SimplexCategory) :
    (O).map (jL (Δ[0] : SSet.{u}) ((std).obj d)) ≫ reverseProbeLeftLeg d = (oIso ⦋0⦌).hom ≫ jR ((std).obj d) (Δ[0] : SSet.{u}) := by
  rw [reverseProbeLeftLeg, ← Category.assoc, simplicialJoinOpIso_inl,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]

private theorem rev_map_rev {c d : SimplexCategory} (f : c ⟶ d) :
    (rv).map ((rv).map f) = f := by ext i; simp

@[reassoc]
private theorem op_std_map {c d : SimplexCategory} (f : c ⟶ d) :
    (O).map (SSet.stdSimplex.{u}.map f) ≫ (oIso d).hom = (oIso c).hom ≫ (std).map ((rv).map f) := by
  have h := stdSimplex_opIso_inv_naturality.{u} ((rv).map f)
  rw [rev_map_rev] at h
  change (std).map ((rv).map f) ≫ (oIso d).inv = (oIso c).inv ≫ (O).map ((std).map f) at h
  apply (cancel_epi (oIso c).inv).mp
  rw [← Category.assoc, ← h]
  simp

@[reassoc]
private theorem reverseProbeLeftLeg_naturality {c d : SimplexCategory} (f : c ⟶ d) :
    (O).map ((JM).map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (std).map f)) ≫ reverseProbeLeftLeg d =
      reverseProbeLeftLeg c ≫ (JM).map ((std).map ((rv).map f) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [reverseProbeLeftLeg, ← Category.assoc, simplicialJoinOpIso_naturality, Category.assoc,
    reverseProbeLeftLeg, Category.assoc, ← (JM).map_comp, ← (JM).map_comp, prod_comp, prod_comp,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, op_std_map]

private theorem reverseProbeCollapse_compatibility (d : SimplexCategory) :
    (O).map (jR (Δ[0] : SSet.{u}) ((std).obj d)) ≫ (reverseProbeLeftLeg d ≫ pushout.inl (jL ((std).obj d) (Δ[0] : SSet.{u})) (τ _)) =
    (O).map (jL ((std).obj d) (Δ[0] : SSet.{u})) ≫ (τ (J ((std).obj d) (Δ[0] : SSet.{u})).op ≫ rightMappingConeSource ((std).obj d)) := by
  rw [reverseProbeLeftLeg_inner_assoc, rightMappingConeSource, ← Category.assoc, ← Category.assoc]
  rw [Category.assoc (oIso d).hom, pushout.condition, ← Category.assoc]
  exact congrArg (· ≫ pushout.inr (jL ((std).obj d) (Δ[0] : SSet.{u})) (τ _))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Reverse the two-cone probe and collapse its new left cone. -/
def reverseProbeCollapse (d : SimplexCategory) :
    (twoConeProbe (SSet.stdSimplex.{u}.obj d)).op ⟶ rightMappingCone ((std).obj d) :=
  (opProbePushout ((std).obj d)).desc (reverseProbeLeftLeg d ≫ pushout.inl _ _)
    (τ (J ((std).obj d) (Δ[0] : SSet.{u})).op ≫ rightMappingConeSource ((std).obj d))
    (reverseProbeCollapse_compatibility d)

@[reassoc]
private theorem reverseProbeCollapse_inl (d : SimplexCategory) :
    (O).map (twoConeProbeInl (SSet.stdSimplex.{u}.obj d)) ≫ reverseProbeCollapse d =
      reverseProbeLeftLeg d ≫ pushout.inl (jL ((std).obj d) (Δ[0] : SSet.{u})) (τ _) :=
  (opProbePushout ((std).obj d)).inl_desc _ _ _

@[reassoc]
private theorem reverseProbeCollapse_inr (d : SimplexCategory) :
    (O).map (twoConeProbeInr (SSet.stdSimplex.{u}.obj d)) ≫ reverseProbeCollapse d =
      τ (J ((std).obj d) (Δ[0] : SSet.{u})).op ≫ rightMappingConeSource ((std).obj d) :=
  (opProbePushout ((std).obj d)).inr_desc _ _ _

private theorem reverseProbeCollapse_naturality {c d : SimplexCategory} (f : c ⟶ d) :
    (O).map (twoConeProbeMap (SSet.stdSimplex.{u}.map f)) ≫ reverseProbeCollapse d =
    reverseProbeCollapse c ≫ rightMappingConeMap ((std).map ((rv).map f)) := by
  apply (opProbePushout ((std).obj c)).hom_ext
  · rw [← Category.assoc, ← (O).map_comp, twoConeProbeInl_map, (O).map_comp, Category.assoc,
      reverseProbeCollapse_inl, reverseProbeLeftLeg_naturality_assoc, reverseProbeCollapse_inl_assoc,
      rightMappingCone_inl_map]
    rfl
  · rw [← Category.assoc, ← (O).map_comp, twoConeProbeInr_map, (O).map_comp, Category.assoc,
      reverseProbeCollapse_inr, reverseProbeCollapse_inr_assoc, rightMappingConeSource_map,
      ← Category.assoc]
    exact congrArg (· ≫ rightMappingConeSource ((std).obj d)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem reverseProbeCollapse_op_target (d : SimplexCategory) :
    (oIso ⦋0⦌).inv ≫ (O).map (twoConeProbeTarget (SSet.stdSimplex.{u}.obj d)) ≫ reverseProbeCollapse d =
      rightMappingConeSource ((std).obj d) := by
  rw [twoConeProbeTarget, (O).map_comp, Category.assoc, reverseProbeCollapse_inr,
    ← Category.assoc, ← Category.assoc]
  exact (congrArg (· ≫ rightMappingConeSource ((std).obj d))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 (Δ[0] : SSet.{u})))).trans (Category.id_comp _)

private theorem reverseProbeCollapse_op_source (d : SimplexCategory) :
    (oIso ⦋0⦌).inv ≫ (O).map (twoConeProbeSource (SSet.stdSimplex.{u}.obj d)) ≫ reverseProbeCollapse d =
      rightMappingConeTarget ((std).obj d) := by
  rw [twoConeProbeSource, (O).map_comp, Category.assoc, reverseProbeCollapse_inl,
    reverseProbeLeftLeg_outer_assoc, Iso.inv_hom_id_assoc]

private theorem opPoint_yonedaEquiv {T : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ T) :
    SSet.yonedaEquiv ((oIso ⦋0⦌).inv ≫ (O).map a) = SSet.opObjEquiv.symm (SSet.yonedaEquiv a) := by
  have h : a = SSet.const (SSet.yonedaEquiv a) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  conv_lhs => rw [h]
  rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc, SSet.yonedaEquiv_const]

private theorem reverseProbeCollapse_source (d : SimplexCategory) :
    (reverseProbeCollapse d).app (op ⦋0⦌) (SSet.opObjEquiv.symm (twoConeTargetVertex (SSet.stdSimplex.{u}.obj d))) =
      source d := by
  rw [twoConeTargetVertex, ← opPoint_yonedaEquiv, ← SSet.yonedaEquiv_comp, Category.assoc,
    reverseProbeCollapse_op_target]
  rfl

private theorem reverseProbeCollapse_target (d : SimplexCategory) :
    (reverseProbeCollapse d).app (op ⦋0⦌) (SSet.opObjEquiv.symm (twoConeSourceVertex (SSet.stdSimplex.{u}.obj d))) =
      target d := by
  rw [twoConeSourceVertex, ← opPoint_yonedaEquiv, ← SSet.yonedaEquiv_comp, Category.assoc,
    reverseProbeCollapse_op_source]
  rfl


private abbrev reversedRightMappingWeight : CosimplicialObject SSet.{u} :=
  SimplexCategory.rev ⋙ rightMappingCoherentWeight R v

private def reversedRightMappingWeightUnit :
    reversedRightMappingWeight.{u} ⟶ std ⋙ (O ⋙ LeanFormalizations.Quasicategories.rightMappingRealization R v) where
  app d := (SSet.stdSimplex.{u}.leftKanExtensionUnit (rightMappingCoherentWeight R v)).app d ≫
    (LeanFormalizations.Quasicategories.rightMappingRealization R v).map (oIso d).inv
  naturality c d f := by
    let L : SSet.{u} ⥤ SSet.{u} := LeanFormalizations.Quasicategories.rightMappingRealization R v
    let η := SSet.stdSimplex.{u}.leftKanExtensionUnit (rightMappingCoherentWeight R v)
    change (rightMappingCoherentWeight R v).map ((rv).map f) ≫ (η.app d ≫ L.map (oIso d).inv) =
      (η.app c ≫ L.map (oIso c).inv) ≫ L.map ((O).map ((std).map f))
    have hη : (rightMappingCoherentWeight R v).map ((rv).map f) ≫ η.app d =
        η.app c ≫ L.map ((std).map ((rv).map f)) := η.naturality ((rv).map f)
    rw [← Category.assoc, hη, Category.assoc, ← L.map_comp, Category.assoc, ← L.map_comp]
    have h := stdSimplex_opIso_inv_naturality.{u} ((rv).map f)
    rw [rev_map_rev] at h
    exact congrArg (fun g ↦ η.app c ≫ L.map g) h

private theorem coherentRealizationOpHomIso_inv_natural_marked {X Y : SSet.{u}} (k : X ⟶ Y)
    {a b : X _⦋0⦌} {a' b' : Y _⦋0⦌}
    (ha : k.app (op ⦋0⦌) a = a') (hb : k.app (op ⦋0⦌) b = b') :
    realizedHomMap R v k ha hb ≫ (coherentRealizationOpHomIso a' b').inv =
      (coherentRealizationOpHomIso a b).inv ≫ realizedHomMap R v ((O).map k)
        (congrArg SSet.opObjEquiv.symm hb) (congrArg SSet.opObjEquiv.symm ha) := by
  subst a'
  subst b'
  apply (cancel_epi (coherentRealizationOpHomIso a b).hom).mp
  apply (cancel_mono (coherentRealizationOpHomIso (k.app _ a) (k.app _ b)).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  exact (coherentRealizationOpHomIso_natural k a b).symm

private def reverseProbeCoherentMap : twoConeCoherentWeight.{u} ⟶ reversedRightMappingWeight where
  app d := (coherentRealizationOpHomIso (twoConeSourceVertex ((std).obj d))
      (twoConeTargetVertex ((std).obj d))).inv ≫
    realizedHomMap R v (reverseProbeCollapse d) (reverseProbeCollapse_source d) (reverseProbeCollapse_target d)
  naturality c d f := by
    let a := twoConeSourceVertex (SSet.stdSimplex.{u}.obj c)
    let b := twoConeTargetVertex (SSet.stdSimplex.{u}.obj c)
    let a' := twoConeSourceVertex (SSet.stdSimplex.{u}.obj d)
    let b' := twoConeTargetVertex (SSet.stdSimplex.{u}.obj d)
    let k := twoConeProbeMap (SSet.stdSimplex.{u}.map f)
    have ha : k.app (op ⦋0⦌) a = a' := twoConeProbeMap_source _
    have hb : k.app (op ⦋0⦌) b = b' := twoConeProbeMap_target _
    have h := coherentRealizationOpHomIso_inv_natural_marked k ha hb
    change realizedHomMap R v k ha hb ≫ ((coherentRealizationOpHomIso a' b').inv ≫ _) =
      ((coherentRealizationOpHomIso a b).inv ≫ _) ≫ _
    rw [← Category.assoc, h, Category.assoc, Category.assoc]
    congr 1
    calc
      _ = realizedHomMap R v (reverseProbeCollapse c ≫ rightMappingConeMap ((std).map ((rv).map f)))
          (x := SSet.opObjEquiv.symm b) (y := SSet.opObjEquiv.symm a)
          (s := source d) (t := target d)
          ((NatTrans.comp_app_apply _ _ _ _).trans ((congrArg _ (reverseProbeCollapse_source c)).trans (map_source ((rv).map f))))
          ((NatTrans.comp_app_apply _ _ _ _).trans ((congrArg _ (reverseProbeCollapse_target c)).trans (map_target ((rv).map f)))) :=
        realizedHomMap_comp R v (reverseProbeCollapse_naturality f)
          (congrArg SSet.opObjEquiv.symm hb) (congrArg SSet.opObjEquiv.symm ha) _ _ _ _
      _ = _ :=
        (realizedHomMap_comp R v rfl (reverseProbeCollapse_source c) (reverseProbeCollapse_target c)
          (map_source ((rv).map f)) (map_target ((rv).map f)) _ _).symm

/-- Extend the reversal and collapse to the original Q-realization of the opposite
of the indexing simplicial set. -/
def reverseProbeRealization :
    twoConeRealization.{u} ⟶ O ⋙ LeanFormalizations.Quasicategories.rightMappingRealization R v :=
  twoConeRealization.descOfIsLeftKanExtension (SSet.stdSimplex.{u}.leftKanExtensionUnit twoConeCoherentWeight)
    _ (reverseProbeCoherentMap ≫ reversedRightMappingWeightUnit)

private theorem reverseProbeRealization_generator {T : SSet.{u}} {d : SimplexCategory}
    (a : SSet.stdSimplex.obj d ⟶ T) :
    (SSet.stdSimplex.{u}.leftKanExtensionUnit twoConeCoherentWeight).app d ≫ twoConeRealization.map a ≫
      reverseProbeRealization.app T =
    reverseProbeCoherentMap.app d ≫ (SSet.stdSimplex.{u}.leftKanExtensionUnit (rightMappingCoherentWeight R v)).app d ≫
      (LeanFormalizations.Quasicategories.rightMappingRealization R v).map ((oIso d).inv ≫ (O).map a) := by
  let Q : SSet.{u} ⥤ SSet.{u} := LeanFormalizations.Quasicategories.rightMappingRealization R v
  rw [reverseProbeRealization.naturality a, ← Category.assoc]
  have h := twoConeRealization.descOfIsLeftKanExtension_fac_app
    (SSet.stdSimplex.{u}.leftKanExtensionUnit twoConeCoherentWeight) _
    (reverseProbeCoherentMap ≫ reversedRightMappingWeightUnit) d
  change (SSet.stdSimplex.{u}.leftKanExtensionUnit twoConeCoherentWeight).app d ≫
    reverseProbeRealization.app (SSet.stdSimplex.obj d) =
      (reverseProbeCoherentMap ≫ reversedRightMappingWeightUnit).app d at h
  rw [h]
  change (reverseProbeCoherentMap.app d ≫ _ ≫ Q.map (oIso d).inv) ≫ Q.map ((O).map a) = _
  simp only [Category.assoc, ← Q.map_comp]
  rfl


/-- Reversing the probes and collapsing their new left cone is a weak equivalence
on their realization over any indexing simplicial set. -/
theorem geometric_reverseProbeRealization (T : SSet.{u}) :
    simplicialGeometricWeakEquivalences (reverseProbeRealization.app T) := by
  let L : SSet.{u} ⥤ SSet.{u} := LeanFormalizations.Quasicategories.rightMappingRealization R v
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : L.IsLeftAdjoint := coherentRightMappingAdjunction.isLeftAdjoint
  let : twoConeRealization.{u}.IsLeftAdjoint :=
    (LeanFormalizations.CompleteSegalSpaces.simplicialWeightsYonedaAdjunction twoConeCoherentWeight).isLeftAdjoint
  let : L.PreservesMonomorphisms :=
    preservesMonomorphisms_of_projection coherentRightMappingAdjunction coherentRightMappingProjection
  let : twoConeRealization.{u}.PreservesMonomorphisms := preservesMonomorphisms_twoConeRealization
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  apply (isIso_toKanHomotopyCategory_map_iff_simplex_tests reverseProbeRealization
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)).2 _ T
  intro n
  let Tn := (Δ[n] : SSet.{u})
  let η := SSet.stdSimplex.{u}.leftKanExtensionUnit twoConeCoherentWeight
  let : IsIso η := (SSet.stdSimplex.{u}.isPointwiseLeftKanExtensionLeftKanExtensionUnit twoConeCoherentWeight).isIso_hom
  have h : η.app ⦋n⦌ ≫ reverseProbeRealization.app Tn =
      reverseProbeCoherentMap.app ⦋n⦌ ≫
        (SSet.stdSimplex.{u}.leftKanExtensionUnit (rightMappingCoherentWeight R v)).app ⦋n⦌ ≫
        L.map (oIso ⦋n⦌).inv :=
    twoConeRealization.descOfIsLeftKanExtension_fac_app η _
      (reverseProbeCoherentMap ≫ reversedRightMappingWeightUnit) ⦋n⦌
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (η.app ⦋n⦌)),
    ← CategoryTheory.Functor.map_comp, h, ← Category.assoc, CategoryTheory.Functor.map_comp,
    isIso_comp_right_iff]
  let e : SSet.stdSimplex.{u} ⋙ L ≅ rightMappingCoherentWeight R v := rightMappingRealizationStdSimplexIso R v
  change IsIso (toKanHomotopyCategory.map (reverseProbeCoherentMap.app ⦋n⦌ ≫ e.inv.app ⦋n⦌))
  rw [CategoryTheory.Functor.map_comp, isIso_comp_right_iff]
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
  exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible _
    (isWeaklyContractible_twoConeCoherentWeight n) (isWeaklyContractible_realizedHom_rightMappingInterval n)

end Reversal
end
end HigherToposTheory

end

section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "R" => coherentRealization
local notation "v" => coherentRealizationObjectsIso
local notation "O" => SSet.opFunctor
local notation "J" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "JM" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor
local notation "jL" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "jR" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "oIso" => SSet.stdSimplex.opIso

variable {C : SSet.{u}} (s t : C _⦋0⦌)

private abbrev pointToLeftMappingIso :
    pointUndercategoryPullback (Straightening.pointMap t) s ≅ leftMappingSpace s t :=
  pullbackSymmetry (SSet.const t) (joinExtensionsProjection (SSet.const s))

private def oppositePointToRightMappingIso :
    (pointUndercategoryPullback (Straightening.pointMap t) s).op ≅
      LeanFormalizations.Quasicategories.rightMappingSpace (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm s) :=
  (O).mapIso (pointToLeftMappingIso s t) ≪≫ leftMappingSpaceOpIso s t

variable {d : SimplexCategory}

private abbrev pointProbeReversedSimplex
    (a : SSet.stdSimplex.{u}.obj d ⟶ pointUndercategoryPullback (Straightening.pointMap t) s) :
    SSet.stdSimplex.obj d ⟶ LeanFormalizations.Quasicategories.rightMappingSpace
      (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm s) :=
  (oIso d).inv ≫ (O).map a ≫ (oppositePointToRightMappingIso s t).hom

private theorem leftAdjunction_right_yoneda (a : SSet.stdSimplex.{u}.obj d ⟶
    joinExtensions (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)) :
    (((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv _
      (Under.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))).symm a).right =
      (SSet.yonedaEquiv a).right := by
  let e := (simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv (SSet.stdSimplex.{u}.obj d)
    (Under.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))
  have h := simplicialJoinUnderLeft_homEquiv_app_right (e.symm a) (op d)
    (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj d)))
  change ((e (e.symm a)).app _ _).right = _ at h
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [← SSet.yonedaEquiv_comp, Category.id_comp] at h
  exact h.symm

private theorem rightAdjunction_right_yoneda {B : SSet.{u}} (y : B _⦋0⦌)
    (a : SSet.stdSimplex.{u}.obj d ⟶ leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B)) :
    (((simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv _
      (Under.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B))).symm a).right =
      (SSet.yonedaEquiv a).right := by
  let e := (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv (SSet.stdSimplex.{u}.obj d)
    (Under.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B))
  have h := simplicialJoinUnderRight_homEquiv_app_right (e.symm a) (op d)
    (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj d)))
  change ((e (e.symm a)).app _ _).right = _ at h
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [← SSet.yonedaEquiv_comp, Category.id_comp] at h
  exact h.symm

private theorem reversedPointAdjoint_left
    (a : SSet.stdSimplex.{u}.obj d ⟶ pointUndercategoryPullback (Straightening.pointMap t) s) :
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _
      (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm s) (pointProbeReversedSimplex s t a)).val =
    (JM).map (𝟙 (SSet.stdSimplex.{u}.obj d) ×ₘ (oIso ⦋0⦌).inv) ≫
      (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) d).inv ≫
      (O).map (SSet.yonedaEquiv (a ≫ pullback.snd _ _)).right := by
  let x := SSet.opObjEquiv.symm t
  let y := SSet.opObjEquiv.symm s
  let b := pointProbeReversedSimplex s t a
  change (((simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv _
    (Under.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C.op))).symm
    (b ≫ pullback.fst (leftJoinExtensionsProjection (SSet.const y)) (SSet.const x))).right = _
  rw [rightAdjunction_right_yoneda]
  dsimp only [b, x, y]
  simp only [pointProbeReversedSimplex, oppositePointToRightMappingIso, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom, Category.assoc]
  have e : (a ≫ (pointToLeftMappingIso s t).hom) ≫
        pullback.fst (joinExtensionsProjection (SSet.const s)) (SSet.const t) =
      a ≫ pullback.snd (Straightening.pointMap t) (joinExtensionsProjection (SSet.const s)) :=
    (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (pullbackSymmetry_hom_comp_fst _ _))
  rw [leftMappingSpaceOpIso_hom_fst, ← CategoryTheory.Functor.map_comp_assoc,
    ← CategoryTheory.Functor.map_comp_assoc, e, ← Category.assoc ((oIso d).inv),
    SSet.yonedaEquiv_comp, yonedaEquiv_map_op, oppositePointUndercategoryIso_app_right,
    Equiv.apply_symm_apply]

private theorem reverseProbeLeftLeg_oppositeUnderJoinSimplexIso (d : SimplexCategory) :
    reverseProbeLeftLeg.{u} d ≫
      (JM).map (𝟙 (SSet.stdSimplex.{u}.obj d) ×ₘ (oIso ⦋0⦌).inv) =
    (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) d).hom := by
  rw [reverseProbeLeftLeg, oppositeUnderJoinSimplexIso, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc,
    ← (JM).map_comp, prod_comp, Category.comp_id, Iso.hom_inv_id]

private theorem pointProbe_left
    (a : SSet.stdSimplex.{u}.obj d ⟶ pointUndercategoryPullback (Straightening.pointMap t) s) :
    twoConeProbeInl _ ≫ undercategoryComparisonProbe (Straightening.pointMap t) s a ≫
      Straightening.pointConeCollapse t = (SSet.yonedaEquiv (a ≫ pullback.snd _ _)).right := by
  let p := Straightening.pointMap t
  let E := pointUndercategoryPullback p s
  let pr : E ⟶ _ := pullback.snd p (joinExtensionsProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))
  let adj := simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})
  let U := Under.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)
  have h := congrArg Under.Hom.right (adj.homEquiv_naturality_left_symm (Y := U) a pr)
  change _ = (JM).map (𝟙 (Δ[0] : SSet.{u}) ×ₘ a) ≫ (universalLeftCone p s).right at h
  change twoConeProbeInl _ ≫ (twoConeProbeMap a ≫ undercategoryToRelativeCone p s) ≫ _ = _
  simp only [Category.assoc]
  rw [twoConeProbeInl_map_assoc, undercategoryToRelativeCone, pushout.inl_desc_assoc]
  have hc : Straightening.base p ≫ Straightening.pointConeCollapse t = 𝟙 C :=
    Straightening.base_pointConeCollapse t
  simp only [Category.assoc, hc]
  exact h.symm.trans (leftAdjunction_right_yoneda s (a ≫ pr))

private theorem pointProbe_right
    (a : SSet.stdSimplex.{u}.obj d ⟶ pointUndercategoryPullback (Straightening.pointMap t) s) :
    twoConeProbeInr _ ≫ undercategoryComparisonProbe (Straightening.pointMap t) s a ≫
      Straightening.pointConeCollapse t = SSet.const t := by
  let p := Straightening.pointMap t
  change twoConeProbeInr _ ≫ (twoConeProbeMap a ≫ undercategoryToRelativeCone p s) ≫ _ = _
  simp only [Category.assoc]
  rw [twoConeProbeInr_map_assoc, undercategoryToRelativeCone, pushout.inr_desc_assoc, Category.assoc,
    Straightening.cone_pointConeCollapse, SSet.comp_const, SSet.comp_const]

/-- Reversing the collapsed point probe gives exactly the standard marked right
mapping-space cone of its corresponding simplex, including the two marks. -/
theorem oppositePointComparisonProbe
    (a : SSet.stdSimplex.{u}.obj d ⟶ pointUndercategoryPullback (Straightening.pointMap t) s) :
    (O).map (undercategoryComparisonProbe (Straightening.pointMap t) s a ≫ Straightening.pointConeCollapse t) =
      reverseProbeCollapse d ≫ LeanFormalizations.Quasicategories.rightMappingMarkedMap
        (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm s) (pointProbeReversedSimplex s t a) := by
  let m := LeanFormalizations.Quasicategories.rightMappingMarkedMap
    (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm s) (pointProbeReversedSimplex s t a)
  apply (opProbePushout (SSet.stdSimplex.{u}.obj d)).hom_ext
  · rw [← (O).map_comp, pointProbe_left, reverseProbeCollapse_inl_assoc]
    change _ = reverseProbeLeftLeg d ≫ pushout.inl _ _ ≫ m
    rw [show pushout.inl (jL (SSet.stdSimplex.{u}.obj d) Δ[0]) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ m =
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _ (pointProbeReversedSimplex s t a)).val from
      rightMappingConeDescEquiv_inl _ _ _ _, reversedPointAdjoint_left, ← Category.assoc,
      reverseProbeLeftLeg_oppositeUnderJoinSimplexIso, Iso.hom_inv_id_assoc]
  · rw [← (O).map_comp, pointProbe_right, reverseProbeCollapse_inr_assoc]
    have h : rightMappingConeSource (SSet.stdSimplex.{u}.obj d) ≫ m = SSet.const (SSet.opObjEquiv.symm t) :=
      (LeanFormalizations.Quasicategories.rightMappingSpaceConeEquiv _ _ _
        (pointProbeReversedSimplex s t a)).property.1
    rw [h, SSet.comp_const]
    let g := SSet.stdSimplex.isTerminalObj₀.from (J (SSet.stdSimplex.{u}.obj d) Δ[0])
    have e : (SSet.const t : J (SSet.stdSimplex.{u}.obj d) Δ[0] ⟶ C) = g ≫ SSet.const t :=
      (SSet.comp_const _ _).symm
    rw [e, (O).map_comp, opFunctor_map_const_vertex, SSet.comp_const, SSet.comp_const]


/-- The point value of the global comparison is the usual right mapping
comparison after reversal, composed with exactly the original point-cone collapse. -/
theorem undercategoryComparison_point :
    undercategoryComparison (Straightening.pointMap t) s ≫ Straightening.pointToRealizedHom R v s t =
      reverseProbeRealization.app _ ≫
        (LeanFormalizations.Quasicategories.rightMappingRealization R v).map (oppositePointToRightMappingIso s t).hom ≫
        LeanFormalizations.Quasicategories.rightMappingComparison R v (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm s) ≫
        (coherentRealizationOpHomIso s t).hom := by
  let E := pointUndercategoryPullback (Straightening.pointMap t) s
  let e := SSet.stdSimplex.{u}.leftKanExtensionObjIsoColimit twoConeCoherentWeight E
  let Q : SSet.{u} ⥤ SSet.{u} := LeanFormalizations.Quasicategories.rightMappingRealization R v
  apply (cancel_epi e.inv).mp
  apply colimit.hom_ext
  intro a
  dsimp only [e, E]
  rw [CategoryTheory.Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc,
    CategoryTheory.Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc,
    undercategoryComparison_ι_assoc]
  let H := Q.map (oppositePointToRightMappingIso s t).hom ≫
    LeanFormalizations.Quasicategories.rightMappingComparison R v (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm s) ≫
    (coherentRealizationOpHomIso s t).hom
  have hgen := congrArg (· ≫ H) (reverseProbeRealization_generator a.hom)
  simp only [Category.assoc] at hgen ⊢
  change _ = (SSet.stdSimplex.{u}.leftKanExtensionUnit twoConeCoherentWeight).app a.left ≫
    twoConeRealization.map a.hom ≫ reverseProbeRealization.app E ≫ H
  rw [hgen]
  dsimp only [H]
  rw [← Q.map_comp_assoc, rightMappingComparison_ι_assoc]
  let b := pointProbeReversedSimplex s t a.hom
  let p := Straightening.pointMap t
  let m := LeanFormalizations.Quasicategories.rightMappingMarkedMap
    (SSet.opObjEquiv.symm t) (SSet.opObjEquiv.symm s) b
  let g := undercategoryComparisonProbe p s a.hom ≫ Straightening.pointConeCollapse t
  have hs : g.app (op ⦋0⦌) (twoConeSourceVertex (SSet.stdSimplex.{u}.obj a.left)) = s :=
    (NatTrans.comp_app_apply _ _ _ _).trans
      ((congrArg _ (undercategoryComparisonProbe_source p s a.hom)).trans (Straightening.pointConeCollapse_atBase s t))
  have ht : g.app (op ⦋0⦌) (twoConeTargetVertex (SSet.stdSimplex.{u}.obj a.left)) = t :=
    (NatTrans.comp_app_apply _ _ _ _).trans
      ((congrArg _ (undercategoryComparisonProbe_target p s a.hom)).trans (Straightening.pointConeCollapse_apex t))
  symm
  calc
    _ = (coherentRealizationOpHomIso (twoConeSourceVertex (SSet.stdSimplex.{u}.obj a.left))
        (twoConeTargetVertex (SSet.stdSimplex.{u}.obj a.left))).inv ≫
        realizedHomMap R v ((O).map g) (congrArg SSet.opObjEquiv.symm ht) (congrArg SSet.opObjEquiv.symm hs) ≫
        (coherentRealizationOpHomIso s t).hom := by
      change ((coherentRealizationOpHomIso _ _).inv ≫
          realizedHomMap R v (reverseProbeCollapse a.left) _ _) ≫
          realizedHomMap R v m _ _ ≫ _ = _
      rw [Category.assoc, ← Category.assoc (realizedHomMap R v _ _ _)]
      congr 1
      exact congrArg (· ≫ (coherentRealizationOpHomIso s t).hom)
        (realizedHomMap_comp R v (oppositePointComparisonProbe s t a.hom).symm
          (reverseProbeCollapse_source a.left) (reverseProbeCollapse_target a.left)
          (LeanFormalizations.Quasicategories.rightMappingMarkedMap_source _ _ _)
          (LeanFormalizations.Quasicategories.rightMappingMarkedMap_target _ _ _) _ _)
    _ = realizedHomMap R v g hs ht := by
      rw [← Category.assoc, ← coherentRealizationOpHomIso_inv_natural_marked g hs ht,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := (realizedHomMap_comp R v rfl
      (undercategoryComparisonProbe_source p s a.hom) (undercategoryComparisonProbe_target p s a.hom)
      (Straightening.pointConeCollapse_atBase s t) (Straightening.pointConeCollapse_apex t) hs ht).symm

/-- A single vertex over a quasicategory suffices for the point test. -/
theorem geometric_undercategoryComparison_point [C.Quasicategory] :
    simplicialGeometricWeakEquivalences (undercategoryComparison (Straightening.pointMap t) s) := by
  let : C.op.Quasicategory := quasicategory_op
  let g := Straightening.pointToRealizedHom R v s t
  have hDegree (n : ℕ) : PreservesColimit
      (span (jL (Δ[0] : SSet.{u}) Δ[0]) (Straightening.pointMap t)) (R ⋙ degree n) := by
    have h : degree.{u} n = degreewiseCategories.{u} ⋙
        (evaluation SimplexCategoryᵒᵖ Cat.{u, u}).obj (op ⦋n⦌) := rfl
    rw [h]
    infer_instance
  let : IsIso g := Straightening.isIso_pointToRealizedHom R coherentRealizationStdSimplexIso v s t hDegree
  have h := congrArg toKanHomotopyCategory.map (undercategoryComparison_point s t)
  simp only [CategoryTheory.Functor.map_comp] at h
  have h₁ := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (geometric_reverseProbeRealization (pointUndercategoryPullback (Straightening.pointMap t) s))
  let t' := SSet.opObjEquiv.symm t
  let s' := SSet.opObjEquiv.symm s
  have h₂ := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_rightMappingComparison t' s')
  rw [rightMappingComparison_eq_shared, CategoryTheory.Functor.map_comp, isIso_comp_left_iff] at h₂
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  apply (isIso_comp_right_iff _ (toKanHomotopyCategory.map g)).mp
  change IsIso (toKanHomotopyCategory.map (undercategoryComparison (Straightening.pointMap t) s) ≫
    toKanHomotopyCategory.map (Straightening.pointToRealizedHom R v s t))
  rw [h]
  infer_instance


end
end HigherToposTheory

end

section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace HigherToposTheory
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "L" => toKanHomotopyCategory
local notation "R" => coherentRealization
local notation "v" => coherentRealizationObjectsIso

private theorem isIso_map_twoConeRealization_map_of_geometricWeakEquivalence
    {S T : SSet.{u}} (f : S ⟶ T) (hf : simplicialGeometricWeakEquivalences f) :
    IsIso ((L).map (twoConeRealization.map f)) := by
  have hS := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_twoConeRealizationProjection S)
  have hT := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_twoConeRealizationProjection T)
  have h := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hf
  rw [← isIso_comp_right_iff _ ((L).map (twoConeRealizationProjection.app T)),
    ← (L).map_comp, twoConeRealizationProjection.naturality, Functor.id_map, (L).map_comp]
  infer_instance

private theorem geometric_sliceUndercategoryComparison_overSimplex
    {C : SSet.{u}} [C.Quasicategory] (s : C _⦋0⦌) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ C) :
    simplicialGeometricWeakEquivalences ((sliceUndercategoryComparison s).app (Over.mk σ)) := by
  let t : C _⦋0⦌ := SSet.yonedaEquiv
    (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≫ σ)
  let P := Over.mk (Straightening.pointMap t)
  let Q := Over.mk σ
  let f : P ⟶ Q := overLastVertex σ
  let A := joinExtensionsProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)
  let W := pointUndercategoryPullbackFunctor s ⋙ twoConeRealization
  let V := twoConeStraighteningValueFunctor s
  let τ : W ⟶ V := sliceUndercategoryComparison s
  have hsrc : IsIso ((L).map (W.map f)) :=
    isIso_map_twoConeRealization_map_of_geometricWeakEquivalence ((Over.pullback A).map f).left
      (geometric_pointUndercategoryPullback_map_overLastVertex s σ)
  have htgt : IsIso ((L).map (V.map f)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (geometric_straighteningValueMap_overLastVertex s σ)
  have hv : IsIso ((L).map (τ.app P)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (geometric_undercategoryComparison_point s t)
  have h := congrArg (L).map (τ.naturality f)
  simp only [Functor.map_comp] at h
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  change IsIso ((L).map (τ.app Q))
  apply (isIso_comp_left_iff ((L).map (W.map f)) _).mp
  rw [h]
  infer_instance

private theorem geometric_undercategoryComparison
    {X C : SSet.{u}} [C.Quasicategory] (p : X ⟶ C) (s : C _⦋0⦌) :
    simplicialGeometricWeakEquivalences (undercategoryComparison p s) := by
  let : twoConeRealization.{u}.IsLeftAdjoint :=
    (LeanFormalizations.CompleteSegalSpaces.simplicialWeightsYonedaAdjunction twoConeCoherentWeight).isLeftAdjoint
  let : twoConeRealization.{u}.PreservesMonomorphisms := preservesMonomorphisms_twoConeRealization
  let : PreservesColimits (pointUndercategoryPullbackFunctor s) :=
    preservesColimits_pointUndercategoryPullbackFunctor s
  let : (pointUndercategoryPullbackFunctor s).PreservesMonomorphisms :=
    preservesMonomorphisms_pointUndercategoryPullbackFunctor s
  let : PreservesColimitsOfSize.{u,u} (twoConeStraighteningValueFunctor s) :=
    preservesColimitsOfSize_twoConeStraighteningValueFunctor s
  let : (twoConeStraighteningValueFunctor s).PreservesMonomorphisms :=
    preservesMonomorphisms_twoConeStraighteningValueFunctor s
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (isIso_toKanHomotopyCategory_map_of_overSimplex_tests (sliceUndercategoryComparison s)
      (fun _ σ ↦ (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (geometric_sliceUndercategoryComparison_overSimplex s σ)) (Over.mk p))

private theorem geometric_strictFiberInclusionInUndercategoryPullback
    {X C : SSet.{u}} [C.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p) (s : C _⦋0⦌) :
    simplicialGeometricWeakEquivalences (strictFiberInclusionInUndercategoryPullback p s) := by
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const s
  let r := joinExtensionsProjection a
  let j : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const (pointUndercategoryIdentity s)
  let f := strictFiberInclusionInUndercategoryPullback p s
  have hf : f ≫ pullback.fst p r = pullback.fst p a := pullback.lift_fst _ _ _
  have hs : pullback.snd p a ≫ j = f ≫ pullback.snd p r := (pullback.lift_snd _ _ _).symm
  have h : IsPullback (pullback.snd p a) f j (pullback.snd p r) := by
    refine IsPullback.of_bot ?_ hs (IsPullback.of_hasPullback p r).flip
    rw [hf, pointUndercategoryIdentity_comp_projection]
    exact (IsPullback.of_hasPullback p a).flip
  have hq := rightFibrations.of_isPullback (IsPullback.of_hasPullback p r) hp
  have hco := (isLeftCofinal_of_leftAnodyne
    (isInitial_pointUndercategoryIdentity s).leftAnodyneExtensions_point).of_isPullback_rightFibration h hq
  exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff f).1
    (simplicialGeometricWeakEquivalences_of_isCofinal ((isLeftCofinal_iff_isCofinal_opFunctor f).1 hco))

private theorem geometric_coherentFirstFiberComparison_of_quasicategory
    {X C : SSet.{u}} [C.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p) (s : C _⦋0⦌) :
    simplicialGeometricWeakEquivalences (coherentFirstFiberComparison p (𝟙 ((R).obj C)) s) := by
  let j := homMap (coherentRelativeConeIdentityIso p).hom
    (coherentRelativeConeIdentityIso_label p s) (coherentRelativeConeIdentityIso_apex p)
  let : IsIso j := CoherentWeight.isIso_homMap_iso (coherentRelativeConeIdentityIso p) _ _
  have hc := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_twoConeRealizationToRightMappingRealization
      (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)))
  have hW := isIso_map_twoConeRealization_map_of_geometricWeakEquivalence _
    (geometric_strictFiberInclusionInUndercategoryPullback p hp s)
  have hE := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (geometric_undercategoryComparison p s)
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  rw [← isIso_comp_right_iff _ ((L).map j), ← (L).map_comp,
    coherentFirstFiberComparison_identity_eq_shared, ← isIso_comp_left_iff
      ((L).map (twoConeRealizationToRightMappingRealization.app _)), ← (L).map_comp,
    ← undercategoryComparison_strictFiber p s, (L).map_comp]
  infer_instance

/-- **HTT Proposition 2.2.3.15.** For every right fibration over any simplicial set,
the canonical Q-realization of a strict vertex fiber maps by a geometric weak equivalence
to the original straightening value at that vertex. -/
public theorem simplicialGeometricWeakEquivalences_coherentFirstFiberComparison
    {X S : SSet.{u}} (p : X ⟶ S) (hp : rightFibrations p) (s : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (coherentFirstFiberComparison p (𝟙 ((R).obj S)) s) :=
  simplicialGeometricWeakEquivalences_coherentFirstFiberComparison_of_quasicategory_case
    geometric_coherentFirstFiberComparison_of_quasicategory p hp s

end
end HigherToposTheory

end
