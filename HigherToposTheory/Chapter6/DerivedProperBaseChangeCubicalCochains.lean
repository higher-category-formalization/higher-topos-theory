module

public import HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalSingular
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Homology.QuasiIso

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst

/-!
# Integral relative cochains of the cubical stages

We dualize the actual relative singular chain complex. Its degreewise free
terms allow homological comparisons to be dualized by chain homotopy rather
than by exactness of the integral dual.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped Simplicial unitInterval

namespace HigherToposTheory.DerivedProperBaseChange

/-- Integral coefficients for the small singular pairs. -/
abbrev integralCoefficient : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

private instance integralCoefficient_projective : Projective integralCoefficient where
  factors {X Y} f e _ := by
    obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective e).mp inferInstance (f (ULift.up 1))
    refine ⟨AddCommGrpCat.ofHom (uliftZMultiplesHom X x), ?_⟩
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv Y).injective
    change e ((1 : ℤ) • x) = f (ULift.up 1)
    rwa [one_zsmul]

private theorem relativeChainProjective (P : SSetPair.{0}) (k : ℕ) :
    Projective ((P.chainComplex integralCoefficient).X k) := by
  let f := P.hom.app (op ⦋k⦌)
  have h := isColimitSigmaConstCokernelCofork integralCoefficient f
  let e := h.coconePointUniqueUpToIso (P.isColimitCokernelCoforkChainComplexX integralCoefficient k)
  apply Projective.of_iso e
  change Projective (∐ fun _ : ((Set.range f)ᶜ : Set _) ↦ integralCoefficient)
  infer_instance

private abbrev dualFunctor :=
  (preadditiveYoneda.obj integralCoefficient).mapHomologicalComplex (ComplexShape.down ℕ).symm

private abbrev dual (K : ChainComplex AddCommGrpCat.{0} ℕ) :
    CochainComplex AddCommGrpCat.{0} ℕ := dualFunctor.obj K.op

/-- Integral cochains of a topological pair are homomorphisms from the relative
singular chains to the integer coefficients, with differential by precomposition. -/
def relativeSingularCochains (P : TopPair.{0}) : CochainComplex AddCommGrpCat.{0} ℕ :=
  dual ((TopPair.toSSetPair.obj P).chainComplex integralCoefficient)

/-- Pullback of relative singular cochains along a map of pairs. -/
def relativeSingularCochainMap {P Q : TopPair.{0}} (f : P ⟶ Q) :
    relativeSingularCochains Q ⟶ relativeSingularCochains P :=
  dualFunctor.map ((opFunctor _ _).map
    (SSetPair.chainComplexMap (TopPair.toSSetPair.map f) integralCoefficient).op)

private def dualEquiv {K L : ChainComplex AddCommGrpCat.{0} ℕ} (e : HomotopyEquiv K L) :
    HomotopyEquiv (dual L) (dual K) where
  hom := dualFunctor.map ((opFunctor _ _).map e.hom.op)
  inv := dualFunctor.map ((opFunctor _ _).map e.inv.op)
  homotopyHomInvId := by
    have h := (preadditiveYoneda.obj integralCoefficient).mapHomotopy e.homotopyInvHomId.op
    exact h.trans (.ofEq (((opFunctor _ _) ⋙ dualFunctor).map_id (op L)))
  homotopyInvHomId := by
    have h := (preadditiveYoneda.obj integralCoefficient).mapHomotopy e.homotopyHomInvId.op
    exact h.trans (.ofEq (((opFunctor _ _) ⋙ dualFunctor).map_id (op K)))

/-- A quasi-isomorphism on the relative singular chains induces one on the
integral relative cochains of the same pairs. -/
theorem quasiIso_relativeSingularCochainMap {P Q : TopPair.{0}} (f : P ⟶ Q)
    (h : QuasiIso (SSetPair.chainComplexMap (TopPair.toSSetPair.map f) integralCoefficient)) :
    QuasiIso (relativeSingularCochainMap f) := by
  have := relativeChainProjective (TopPair.toSSetPair.obj P)
  have := relativeChainProjective (TopPair.toSSetPair.obj Q)
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective _).mp h
  have h' := (dualEquiv e).quasiIso_hom
  change QuasiIso (dualFunctor.map ((opFunctor _ _).map e.hom.op)) at h'
  rw [he] at h'
  exact h'

private abbrev singleChains (d : ℕ) :=
  (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) d).obj integralCoefficient

private instance (d k : ℕ) : Projective ((singleChains d).X k) := by
  by_cases h : k = d
  · subst k
    exact Projective.of_iso (singleObjXSelf _ _ _).symm inferInstance
  · exact (isZero_single_obj_X _ _ _ _ h).projective

private def orientedChainMap {K : ChainComplex AddCommGrpCat.{0} ℕ} {d : ℕ}
    (e : integralCoefficient ≅ K.homology d) : singleChains d ⟶ K :=
  mkHomFromSingle (Projective.factorThru e.hom (K.homologyπ d) ≫ K.iCycles d)
    (fun k _ ↦ by simp)

private theorem orientedChainMap_homology {K : ChainComplex AddCommGrpCat.{0} ℕ} {d : ℕ}
    (e : integralCoefficient ≅ K.homology d) :
    (singleObjHomologySelfIso _ _ _).inv ≫ homologyMap (orientedChainMap e) d = e.hom := by
  let f := orientedChainMap e
  let a := Projective.factorThru e.hom (K.homologyπ d)
  have h : (singleObjCyclesSelfIso _ _ _).inv ≫ cyclesMap f d = a := by
    apply (cancel_mono (K.iCycles d)).mp
    rw [Category.assoc, cyclesMap_i]
    unfold f orientedChainMap
    simp only [mkHomFromSingle_f, singleObjCyclesSelfIso_inv_iCycles_assoc, Iso.inv_hom_id_assoc]
    rfl
  change (singleObjHomologySelfIso _ _ _).inv ≫ homologyMap f d = _
  rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc, homologyπ_naturality, ← Category.assoc,
    h, Projective.factorThru_comp]

private theorem quasiIso_orientedChainMap {K : ChainComplex AddCommGrpCat.{0} ℕ} {d : ℕ}
    (e : integralCoefficient ≅ K.homology d) (h : ∀ k, k ≠ d → IsZero (K.homology k)) :
    QuasiIso (orientedChainMap e) := by
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hk : k = d
  · subst k
    have he : IsIso ((singleObjHomologySelfIso _ _ _).inv ≫ homologyMap (orientedChainMap e) d) :=
      orientedChainMap_homology e ▸ inferInstanceAs (IsIso e.hom)
    exact IsIso.of_isIso_comp_left (singleObjHomologySelfIso _ _ _).inv _
  · exact (isZero_single_obj_homology _ _ _ _ hk).isIso (h k hk) _

/-- An orientation and vanishing for relative integral singular homology
compute the actual integral cochain complex up to homotopy. -/
private def relativeCochainsHomotopyEquiv (P : TopPair.{0}) (d : ℕ)
    (e : integralCoefficient ≅ (TopPair.toSSetPair.obj P).homology integralCoefficient d)
    (h : ∀ k, k ≠ d → IsZero ((TopPair.toSSetPair.obj P).homology integralCoefficient k)) :
    HomotopyEquiv (relativeSingularCochains P) (dual (singleChains d)) := by
  letI := relativeChainProjective (TopPair.toSSetPair.obj P)
  exact dualEquiv ((ChainComplex.quasiIso_iff_of_projective _).mp
    (quasiIso_orientedChainMap e h)).choose

private theorem dualSingle_d (d i j : ℕ) : (dual (singleChains d)).d i j = 0 := by
  change (preadditiveYoneda.obj integralCoefficient).map (((singleChains d).d j i).op) = 0
  rw [single_obj_d, op_zero, Functor.map_zero]

private def dualSingleHomology (d k : ℕ) :
    (dual (singleChains d)).homology k ≅ (dual (singleChains d)).X k :=
  ((dual (singleChains d)).isoHomologyπ _ k rfl (dualSingle_d d _ _)).symm ≪≫
    (dual (singleChains d)).iCyclesIso k _ rfl (dualSingle_d d _ _)

private def dualSingleCoefficientIso (d : ℕ) :
    (dual (singleChains d)).X d ≅ AddCommGrpCat.of ℤ :=
  (preadditiveYoneda.obj integralCoefficient).mapIso (singleObjXSelf _ d integralCoefficient).symm.op ≪≫
    ((AddCommGrpCat.uliftZMultiplesAddEquiv integralCoefficient).trans AddEquiv.ulift).toAddCommGrpIso

/-- The cohomology in the distinguished degree, with its identification
induced by evaluation on a class given by the integral orientation. -/
def relativeSingularCohomologyIso (P : TopPair.{0}) (d : ℕ)
    (e : integralCoefficient ≅ (TopPair.toSSetPair.obj P).homology integralCoefficient d)
    (h : ∀ k, k ≠ d → IsZero ((TopPair.toSSetPair.obj P).homology integralCoefficient k)) :
    (relativeSingularCochains P).homology d ≅ AddCommGrpCat.of ℤ := by
  let E := relativeCochainsHomotopyEquiv P d e h
  have := E.quasiIso_hom
  have := (quasiIsoAt_iff_isIso_homologyMap E.hom d).mp inferInstance
  exact asIso (homologyMap E.hom d) ≪≫ dualSingleHomology d d ≪≫ dualSingleCoefficientIso d

/-- Cohomology vanishes outside the degree of the sole integral homology group. -/
theorem isZero_relativeSingularCohomology_of_concentrated (P : TopPair.{0}) (d : ℕ)
    (e : integralCoefficient ≅ (TopPair.toSSetPair.obj P).homology integralCoefficient d)
    (h : ∀ k, k ≠ d → IsZero ((TopPair.toSSetPair.obj P).homology integralCoefficient k))
    (k : ℕ) (hk : k ≠ d) : IsZero ((relativeSingularCochains P).homology k) := by
  let E := relativeCochainsHomotopyEquiv P d e h
  have := E.quasiIso_hom
  have := (quasiIsoAt_iff_isIso_homologyMap E.hom k).mp inferInstance
  apply IsZero.of_iso _ (asIso (homologyMap E.hom k) ≪≫ dualSingleHomology d k)
  exact Functor.map_isZero (preadditiveYoneda.obj integralCoefficient)
    ((isZero_single_obj_X _ _ _ _ hk).op)

/-- The box-to-slice projection gives an isomorphism on relative cohomology. -/
def stageBoxSingularCohomologyIso {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → ProperBaseChangeCounterexample.BasicUnitInterval) (k : ℕ) :
    (relativeSingularCochains (stageSlicePair hm J)).homology k ≅
      (relativeSingularCochains (stageBoxPair hm J)).homology k := by
  let f := stageBoxToSlice hm J
  have h : QuasiIso (SSetPair.chainComplexMap (TopPair.toSSetPair.map f) integralCoefficient) := by
    rw [quasiIso_iff]
    intro j
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (SSetPair.homologyMap (TopPair.toSSetPair.map (stageBoxToSlice hm J))
      integralCoefficient j)
    rw [← stageBoxSingularHomologyIso_hom]
    infer_instance
  have := quasiIso_relativeSingularCochainMap f h
  have := (quasiIsoAt_iff_isIso_homologyMap (relativeSingularCochainMap f) k).mp inferInstance
  exact asIso (homologyMap (relativeSingularCochainMap f) k)

/-- If every prefix interval is interior, the inherited slice pair is the
compact free cube with its full boundary. -/
theorem stageSlicePair_eq_cube {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → ProperBaseChangeCounterexample.BasicUnitInterval)
    (h : ∀ i, (0 : unitInterval) ∉ (J i).set ∧ (1 : unitInterval) ∉ (J i).set) :
    stageSlicePair hm J = cubeSingularPair (n + 1 - m) := by
  have h' : ¬ ∃ i, (0 : unitInterval) ∈ (J i).set ∨ (1 : unitInterval) ∈ (J i).set :=
    fun ⟨i, hi⟩ ↦ hi.elim (h i).1 (h i).2
  exact congrArg TopPair.ofSubset (Set.ext fun _ ↦ or_iff_right h')

/-- A stage box with an endpoint in its controlled prefix has acyclic
relative singular cochains. -/
theorem stageBoxSingularCochains_acyclic {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → ProperBaseChangeCounterexample.BasicUnitInterval)
    (h : ∃ i, (0 : unitInterval) ∈ (J i).set ∨ (1 : unitInterval) ∈ (J i).set) :
    (relativeSingularCochains (stageBoxPair hm J)).Acyclic := by
  rw [acyclic_iff]
  intro k
  apply (exactAt_iff_isZero_homology _ _).mpr
  apply IsZero.of_iso _ (stageBoxSingularCohomologyIso hm J k).symm
  let P := stageSlicePair hm J
  let g : P.fst ⟶ P.snd := TopCat.ofHom
    ⟨fun y ↦ ⟨y, Or.inl h⟩, continuous_id.subtype_mk _⟩
  have : IsIso P.map := ⟨g, TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl),
    TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl)⟩
  have : IsIso (TopPair.toSSetPair.obj P).hom :=
    inferInstanceAs (IsIso (TopCat.toSSet.map P.map))
  have hz := (TopPair.toSSetPair.obj P).isZero_chainComplex integralCoefficient
  exact (homologyFunctor _ _ k).map_isZero
    (dualFunctor.map_isZero ((opFunctor _ _).map_isZero hz.op))

end HigherToposTheory.DerivedProperBaseChange
