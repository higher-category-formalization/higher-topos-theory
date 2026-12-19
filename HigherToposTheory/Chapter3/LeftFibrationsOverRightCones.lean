/-
`rightFibrations_initialEndpoint` adapts the private `rightFibrations_initialPoint` test in
LeanFormalizations/Quasicategories/RightFibrationTransportClassTests.lean at
add9228c0df77a23adcc9653d123929c556bdde1.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
public import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence

/-!
# Left fibrations over right cones

For a left fibration over a right cone, the inclusion of its restriction to
the base is left anodyne exactly when it is a geometric weak equivalence.
Factor the inclusion by the ordinary left-horn factorization. The base
inclusion is a right fibration, so its pullback preserves the left anodyne
factor. The comparison on the remaining vertex uses smoothness at the apex.

This supplies the geometric comparison used in
[HTT Proposition 3.3.4.5 and Corollary 3.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories

/-- The initial endpoint of the walking arrow is a right fibration. Its right horn
lifts because the final vertex of the simplex is already at the initial endpoint. -/
theorem rightFibrations_initialEndpoint :
    rightFibrations (SSet.stdSimplex.δ.{u} (1 : Fin 2)) := by
  rw [SSet.stdSimplex.δ_one_eq_const]
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
      apply (mem_horn_iff_notMem_range _ i).2
      refine ⟨0, (ne_of_gt hi).symm, ?_⟩
      rintro ⟨j, hj⟩
      have h := congrArg Fin.val hj
      change n + 1 = (0 : ℕ) at h
      omega⟩
  have hb : (b.app (op ⦋0⦌) v.val) 0 = 0 := by
    have h := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v
    exact (congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) h).symm
  have ht : SSet.yonedaEquiv b (Fin.last (n + 1)) = 0 := by
    have h := SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv b)
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)))
    rw [Equiv.symm_apply_apply] at h
    exact (congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) h).symm.trans hb
  refine CommSq.HasLift.mk' ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
  rw [SSet.comp_const]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  change (0 : Fin 2) = SSet.yonedaEquiv b j
  exact (Fin.zero_le _).antisymm ((stdSimplex.monotone_apply _ (Fin.le_last j)).trans_eq ht)

/-- The left inclusion of a join is the pullback of the initial endpoint of
its interval coordinate, hence is a right fibration. -/
theorem rightFibrations_simplicialJoinInl (K T : SSet.{u}) :
    rightFibrations (HigherToposTheory.simplicialJoinInl K T) :=
  rightFibrations.of_isPullback
    (isPullback_simplicialJoinInl_color K T).flip rightFibrations_initialEndpoint

private abbrev coneBase (K : SSet.{u}) := simplicialRightConeDiagram.app K
private abbrev conePoint (K : SSet.{u}) := simplicialRightConePoint.app K

private theorem conePoint_rightAnodyne (K : SSet.{u}) : rightAnodyneExtensions (conePoint K) :=
  rightAnodyneExtensions_simplicialJoinInr_point K

private theorem coneVertex_cases (K : SSet.{u})
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K) :
    (∃ w : (Δ[0] : SSet.{u}) ⟶ K, w ≫ coneBase K = v) ∨ v = conePoint K := by
  rcases simplicialJoin_vertex_mem_range K Δ[0] (SSet.yonedaEquiv v) with ⟨w, hw⟩ | ⟨w, hw⟩
  · left
    refine ⟨SSet.yonedaEquiv.symm w, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hw
  · right
    let c : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K := conePoint K
    let wMap : (Δ[0] : SSet.{u}) ⟶ Δ[0] := SSet.yonedaEquiv.symm w
    have h : wMap = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    have he : wMap ≫ c = v := SSet.yonedaEquiv.injective (by
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm w ≫ c) = SSet.yonedaEquiv v
      rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
      exact hw)
    exact he.symm.trans ((congrArg (· ≫ c) h).trans (Category.id_comp c))

/-- The actual apex fiber inclusion is right anodyne, by smooth base change
of the right-anodyne apex map. -/
theorem rightAnodyneExtensions_leftFibration_rightCone_apexInclusion {K E : SSet.{u}}
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p) :
    rightAnodyneExtensions (pullback.fst p (simplicialRightConePoint.app K)) := by
  let t := conePoint K
  let a : Over.mk t ⟶ Over.mk (𝟙 (simplicialRightCone K)) := Over.homMk t (Category.comp_id _)
  let f := ((Over.pullback p).map a).left
  have hf : rightAnodyneExtensions f :=
    (smoothMaps_of_leftFibrations hp) a (conePoint_rightAnodyne K)
  let e : Arrow.mk f ≅ Arrow.mk (pullback.fst p t) :=
    Arrow.isoMk (pullbackSymmetry t p) (asIso (pullback.snd (𝟙 _) p)) (by
      change (pullbackSymmetry t p).hom ≫ pullback.fst p t = f ≫ pullback.snd (𝟙 _) p
      rw [pullbackSymmetry_hom_comp_fst]
      exact (pullback.lift_snd _ _ _).symm)
  exact (rightFibrations.llp.arrow_mk_iso_iff e).1 hf

/-- The inclusion of the apex fiber into the total space of a left fibration
over a right cone is cofinal. -/
theorem isCofinal_leftFibration_rightCone_apexInclusion {K E : SSet.{u}}
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p) :
    IsCofinal (pullback.fst p (simplicialRightConePoint.app K)) :=
  isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
    (rightAnodyneExtensions_leftFibration_rightCone_apexInclusion p hp))

private theorem isIso_localized_coneApex {K E : SSet.{u}}
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p) :
    IsIso (toKanHomotopyCategory.map (pullback.fst p (conePoint K))) :=
  isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_of_isCofinal
      (isCofinal_leftFibration_rightCone_apexInclusion p hp))

private theorem pullback_counit_left {A B : SSet.{u}} (j : A ⟶ B) [Mono j] (E : Over B) :
    IsIso (((Over.pullback j).map ((Over.mapPullbackAdj j).counit.app E)).left) := by
  let F := Over.mapPullbackAdj j
  let D := (Over.pullback j).obj E
  let u₀ := (F.unit.app D).left
  have hp : IsPullback (𝟙 D.left) D.hom (D.hom ≫ j) j :=
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  have hu : u₀ = hp.isoPullback.hom := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst (𝟙 _) _ _).trans hp.isoPullback_hom_fst.symm
    · exact (pullback.lift_snd (𝟙 _) _ _).trans hp.isoPullback_hom_snd.symm
  let : IsIso u₀ := hu.symm ▸ inferInstance
  have he : u₀ ≫ (((Over.pullback j).map (F.counit.app E)).left) = 𝟙 D.left :=
    congrArg Over.Hom.left (F.right_triangle_components E)
  have hId : IsIso (𝟙 D.left) := inferInstance
  have : IsIso (u₀ ≫ (((Over.pullback j).map (F.counit.app E)).left)) := he.symm ▸ hId
  exact IsIso.of_isIso_comp_left u₀ _

private abbrev localizedPullback {A B : SSet.{u}} (j : A ⟶ B) :=
  Over.pullback j ⋙ Over.forget A ⋙ toKanHomotopyCategory

private theorem isIso_leftFibrationComparison_apex {K : SSet.{u}}
    {X Y : Over (simplicialRightCone K)} (q : X ⟶ Y)
    (hx : leftFibrations X.hom) (hy : leftFibrations Y.hom)
    (hq : IsIso (toKanHomotopyCategory.map q.left)) :
    IsIso ((localizedPullback (conePoint K)).map q) := by
  let t := conePoint K
  let m := ((Over.pullback t).map q).left
  let a := pullback.fst X.hom t
  let b := pullback.fst Y.hom t
  have h : m ≫ b = a ≫ q.left :=
    pullback.lift_fst (a ≫ q.left) (pullback.snd X.hom t) _
  let : IsIso (toKanHomotopyCategory.map a) := isIso_localized_coneApex X.hom hx
  let : IsIso (toKanHomotopyCategory.map b) := isIso_localized_coneApex Y.hom hy
  have hcomp : IsIso (toKanHomotopyCategory.map m ≫ toKanHomotopyCategory.map b) := by
    rw [← Functor.map_comp, h, Functor.map_comp]
    infer_instance
  change IsIso (toKanHomotopyCategory.map m)
  exact IsIso.of_isIso_comp_right (toKanHomotopyCategory.map m) (toKanHomotopyCategory.map b)

/-- For a left fibration over a right cone, the inclusion of the total space
over the base is left anodyne if it is a geometric weak equivalence. -/
theorem leftAnodyneExtensions_rightConeBaseInclusion_of_geometric {K E : SSet.{u}}
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p)
    (h : simplicialGeometricWeakEquivalences (pullback.fst p (simplicialRightConeDiagram.app K))) :
    leftAnodyneExtensions (pullback.fst p (simplicialRightConeDiagram.app K)) := by
  let j := coneBase K
  let Y := Over.mk p
  let X := (Over.map j).obj ((Over.pullback j).obj Y)
  let a : X ⟶ Y := (Over.mapPullbackAdj j).counit.app Y
  have ha : a.left = pullback.fst p j := rfl
  let F := factorizationData leftAnodyneExtensions leftFibrations a.left
  let M := Over.mk (F.p ≫ p)
  let i : X ⟶ M := Over.homMk F.i (by
    change F.i ≫ F.p ≫ p = X.hom
    rw [← Category.assoc, F.fac]
    exact Over.w a)
  let q : M ⟶ Y := Over.homMk F.p rfl
  have fac : i ≫ q = a := Over.OverMorphism.ext F.fac
  have hM : leftFibrations M.hom := leftFibrations.comp_mem _ _ F.hp hp
  let : IsIso (toKanHomotopyCategory.map a.left) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ (ha.symm ▸ h)
  let : IsIso (toKanHomotopyCategory.map i.left) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ F.hi)
  have hq : IsIso (toKanHomotopyCategory.map q.left) := by
    have hh : IsIso (toKanHomotopyCategory.map i.left ≫ toKanHomotopyCategory.map q.left) := by
      rw [← Functor.map_comp]
      change IsIso (toKanHomotopyCategory.map (i ≫ q).left)
      rw [fac]
      infer_instance
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map i.left) _
  let : Mono j := (isPullback_simplicialJoinInl_color K (Δ[0] : SSet.{u})).mono_fst_of_mono
  have hJ : rightFibrations j := rightFibrations_simplicialJoinInl K Δ[0]
  let R := Over.pullback j
  let hA : IsIso ((Over.forget K).map (R.map a)) := pullback_counit_left j Y
  let : IsIso (R.map a) := isIso_of_reflects_iso (R.map a) (Over.forget K)
  have hYj : leftFibrations (R.obj Y).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p j) hp
  have hXj : leftFibrations (R.obj X).hom := by
    rw [← Over.w (R.map a)]
    exact leftFibrations.comp_mem _ _ (MorphismProperty.of_isIso _ _) hYj
  have hMj : leftFibrations (R.obj M).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback M.hom j) hM
  have hiJ : leftAnodyneExtensions (R.map i).left :=
    leftAnodyne_pullback_of_rightFibrations hJ i F.hi
  have hOld (w : (Δ[0] : SSet.{u}) ⟶ K) : IsIso ((localizedPullback (w ≫ j)).map q) := by
    let G := R ⋙ localizedPullback w
    have hGi : IsIso (G.map i) :=
      kanIso_pullback_of_leftAnodyne_of_leftFibrations (R.map i) hXj hMj hiJ w
    have hGa : IsIso (G.map a) := (localizedPullback w).map_isIso (R.map a)
    have hGiq : IsIso (G.map i ≫ G.map q) := by
      rw [← G.map_comp, fac]
      exact hGa
    have hGq : IsIso (G.map q) := IsIso.of_isIso_comp_left (G.map i) (G.map q)
    exact (NatIso.isIso_map_iff
      (Functor.isoWhiskerRight (Over.pullbackComp w j) (Over.forget _ ⋙ toKanHomotopyCategory)) q).2 hGq
  have hFib (v : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K) :
      IsIso ((localizedPullback v).map q) := by
    rcases coneVertex_cases K v with ⟨w, rfl⟩ | rfl
    · exact hOld w
    · exact isIso_leftFibrationComparison_apex q hM hp hq
  have hTriv := rlp_monomorphisms_of_leftFibration_comparison q F.hp hp hFib
  have haMono : Mono a.left := (IsPullback.of_hasPullback p j).mono_fst_of_mono
  let : HasLiftingProperty a.left F.p := hTriv a.left (monomorphisms.infer_property a.left)
  exact leftFibrations.llp.of_retract (RetractArrow.ofLeftLiftingProperty (f := a.left) F.fac) F.hi

/-- Geometric equivalence of the total-space inclusion over the base of a right cone
is equivalent to left anodyneness of that inclusion. -/
theorem leftAnodyneExtensions_rightConeBaseInclusion_iff {K E : SSet.{u}}
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p) :
    leftAnodyneExtensions (pullback.fst p (simplicialRightConeDiagram.app K)) ↔
      simplicialGeometricWeakEquivalences (pullback.fst p (simplicialRightConeDiagram.app K)) :=
  ⟨fun h ↦ simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _ h),
    leftAnodyneExtensions_rightConeBaseInclusion_of_geometric p hp⟩

/-- A geometric equivalence of the base inclusion over a right cone gives a
covariant equivalence in the Book's left-cone comparison test. -/
theorem covariantEquivalences_rightConeBaseInclusion_of_geometric {K E : SSet.{u}}
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p)
    (h : simplicialGeometricWeakEquivalences (pullback.fst p (simplicialRightConeDiagram.app K))) :
    covariantEquivalences (simplicialRightCone K)
      ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app (Over.mk p)) :=
  covariantEquivalences_of_isLeftAnodyne _ ((isLeftAnodyne_iff_leftAnodyneExtensions _).2
    (leftAnodyneExtensions_rightConeBaseInclusion_of_geometric p hp h))

/-- The geometric hypothesis also implies the covariant equivalence condition
as printed in HTT Proposition 3.3.4.5(2). -/
theorem covariantHEquivalences_rightConeBaseInclusion_of_geometric {K E : SSet.{u}}
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p)
    (h : simplicialGeometricWeakEquivalences (pullback.fst p (simplicialRightConeDiagram.app K))) :
    covariantHEquivalences (simplicialRightCone K)
      ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app (Over.mk p)) :=
  covariantHEquivalences_of_isLeftAnodyne _ ((isLeftAnodyne_iff_leftAnodyneExtensions _).2
    (leftAnodyneExtensions_rightConeBaseInclusion_of_geometric p hp h))

/-- Conditions (2) and (3) of HTT Proposition 3.3.4.5 are equivalent for
the actual restriction of a left fibration to the base of any right cone. -/
theorem covariantHEquivalences_rightConeBaseInclusion_iff_geometric {K E : SSet.{u}}
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p) :
    covariantHEquivalences (simplicialRightCone K)
      ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app (Over.mk p)) ↔
      simplicialGeometricWeakEquivalences (pullback.fst p (simplicialRightConeDiagram.app K)) :=
  ⟨fun h ↦ simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration _ hp h,
    covariantHEquivalences_rightConeBaseInclusion_of_geometric p hp⟩

/-- The actual apex fiber of a left fibration over a right cone represents
its total space in the Kan homotopy category. -/
def rightConeApexTotalIso {K E : SSet.{u}} (p : E ⟶ simplicialRightCone K)
    (hp : leftFibrations p) :
    toKanHomotopyCategory.obj (pullback p (simplicialRightConePoint.app K)) ≅
      toKanHomotopyCategory.obj E := by
  letI : IsIso (toKanHomotopyCategory.map (pullback.fst p (simplicialRightConePoint.app K))) :=
    isIso_localized_coneApex p hp
  exact asIso (toKanHomotopyCategory.map (pullback.fst p (simplicialRightConePoint.app K)))

@[simp]
theorem rightConeApexTotalIso_hom {K E : SSet.{u}} (p : E ⟶ simplicialRightCone K)
    (hp : leftFibrations p) :
    (rightConeApexTotalIso p hp).hom =
      toKanHomotopyCategory.map (pullback.fst p (simplicialRightConePoint.app K)) := by
  simp [rightConeApexTotalIso]

/-- If the restriction includes by a geometric equivalence, the apex fiber
and the restricted total space represent the same object in the Kan homotopy category. -/
def rightConeApexBaseIso {K E : SSet.{u}} (p : E ⟶ simplicialRightCone K)
    (hp : leftFibrations p)
    (h : simplicialGeometricWeakEquivalences (pullback.fst p (simplicialRightConeDiagram.app K))) :
    toKanHomotopyCategory.obj (pullback p (simplicialRightConePoint.app K)) ≅
      toKanHomotopyCategory.obj (pullback p (simplicialRightConeDiagram.app K)) := by
  letI := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ h
  exact rightConeApexTotalIso p hp ≪≫ (asIso (toKanHomotopyCategory.map
    (pullback.fst p (simplicialRightConeDiagram.app K)))).symm

/-- The comparison of the apex fiber with the restricted total space identifies
their actual inclusions into the total space. -/
@[reassoc (attr := simp)]
theorem rightConeApexBaseIso_hom_comp {K E : SSet.{u}} (p : E ⟶ simplicialRightCone K)
    (hp : leftFibrations p)
    (h : simplicialGeometricWeakEquivalences (pullback.fst p (simplicialRightConeDiagram.app K))) :
    (rightConeApexBaseIso p hp h).hom ≫
        toKanHomotopyCategory.map (pullback.fst p (simplicialRightConeDiagram.app K)) =
      toKanHomotopyCategory.map (pullback.fst p (simplicialRightConePoint.app K)) := by
  simp [rightConeApexBaseIso]

/-- The apex-to-base comparison is natural for maps of left fibrations
covering a map of the indexing simplicial sets and its induced map of right
cones. Both vertical maps in the comparison are the actual pullback maps. -/
theorem rightConeApexBaseIso_naturality {K K' E E' : SSet.{u}}
    (p : E ⟶ simplicialRightCone K) (p' : E' ⟶ simplicialRightCone K')
    (hp : leftFibrations p) (hp' : leftFibrations p')
    (h : simplicialGeometricWeakEquivalences (pullback.fst p (simplicialRightConeDiagram.app K)))
    (h' : simplicialGeometricWeakEquivalences (pullback.fst p' (simplicialRightConeDiagram.app K')))
    (k : K ⟶ K') (f : E ⟶ E') (hf : f ≫ p' = p ≫ simplicialRightConeFunctor.map k) :
    toKanHomotopyCategory.map
        (pullback.map p (simplicialRightConePoint.app K) p' (simplicialRightConePoint.app K')
          f (𝟙 Δ[0]) (simplicialRightConeFunctor.map k) hf.symm (simplicialRightConePoint.naturality k).symm) ≫
      (rightConeApexBaseIso p' hp' h').hom =
    (rightConeApexBaseIso p hp h).hom ≫
      toKanHomotopyCategory.map
        (pullback.map p (simplicialRightConeDiagram.app K) p' (simplicialRightConeDiagram.app K')
          f k (simplicialRightConeFunctor.map k) hf.symm (simplicialRightConeDiagram.naturality k).symm) := by
  let L := toKanHomotopyCategory.{u}
  let a := pullback.map p (conePoint K) p' (conePoint K') f (𝟙 Δ[0])
    (simplicialRightConeFunctor.map k) hf.symm (simplicialRightConePoint.naturality k).symm
  let b := pullback.map p (coneBase K) p' (coneBase K') f k
    (simplicialRightConeFunctor.map k) hf.symm (simplicialRightConeDiagram.naturality k).symm
  have : IsIso (L.map (pullback.fst p' (coneBase K'))) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ h'
  change L.map a ≫ (rightConeApexBaseIso p' hp' h').hom =
    (rightConeApexBaseIso p hp h).hom ≫ L.map b
  apply (cancel_mono (L.map (pullback.fst p' (coneBase K')))).1
  have ha : L.map a ≫ L.map (pullback.fst p' (conePoint K')) =
      L.map (pullback.fst p (conePoint K)) ≫ L.map f := by
    rw [← L.map_comp, ← L.map_comp]
    exact congrArg L.map (pullback.lift_fst _ _ _)
  have hb : L.map b ≫ L.map (pullback.fst p' (coneBase K')) =
      L.map (pullback.fst p (coneBase K)) ≫ L.map f := by
    rw [← L.map_comp, ← L.map_comp]
    exact congrArg L.map (pullback.lift_fst _ _ _)
  rw [Category.assoc, rightConeApexBaseIso_hom_comp, ha, Category.assoc, hb,
    ← Category.assoc, rightConeApexBaseIso_hom_comp]

end

end HigherToposTheory
