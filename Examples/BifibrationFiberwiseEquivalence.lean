module

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.BifibrationFiberwiseEquivalence
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Examples for HTT Proposition 2.4.7.6

1. A genuine non-constant, moving positive example over a non-quasicategory base `Λ[2, 1] ⊗ Λ[2, 1]`:
   we pull back the arrow bifibration `(ihom Δ[1]).obj Δ[2] ⟶ Δ[2] ⊗ Δ[2]` along
   `Λ[2, 1].ι ⊗ₘ Λ[2, 1].ι` to get a bifibration `qX : X ⟶ Λ[2, 1] ⊗ Λ[2, 1]` whose fibers
   genuinely vary (nonempty over `(2, 0)` and empty over `(0, 2)`). Inserting `coherentIso.x₀`
   into `Y = X ⊗ coherentIso` gives a non-surjective map `p : X ⟶ Y` of bifibrations over
   `Λ[2, 1] ⊗ Λ[2, 1]` that induces a simplicial homotopy equivalence on every strict vertex fiber,
   and `categoricalEquivalence_of_bifibration_vertexFibers` concludes that `p` is a categorical
   equivalence.
2. A counterexample showing the fiberwise homotopy-equivalence hypothesis cannot be dropped:
   the map from the empty simplicial set `∂Δ[0] ⟶ Δ[1] ⊗ Δ[1]` over `𝟙 (Δ[1] ⊗ Δ[1])` is a map
   of bifibrations that fails to be a categorical equivalence.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

private abbrev hornBase : SSet.{0} := (Λ[2, 1] : SSet.{0})

private noncomputable abbrev arrProj :
    ((ihom (Δ[1] : SSet.{0})).obj (Δ[2] : SSet.{0})) ⟶ (Δ[2] : SSet.{0}) ⊗ (Δ[2] : SSet.{0}) :=
  lift (arrowEndpoint (Δ[2] : SSet.{0}) 1) (arrowEndpoint (Δ[2] : SSet.{0}) 0)

private noncomputable abbrev baseInclusion :
    hornBase ⊗ hornBase ⟶ (Δ[2] : SSet.{0}) ⊗ (Δ[2] : SSet.{0}) :=
  (horn 2 1).ι ⊗ₘ (horn 2 1).ι

private noncomputable abbrev totalX : SSet.{0} :=
  pullback arrProj baseInclusion

private noncomputable abbrev qX : totalX ⟶ hornBase ⊗ hornBase :=
  pullback.snd arrProj baseInclusion

private noncomputable abbrev totalY : SSet.{0} :=
  totalX ⊗ coherentIso.{0}

private noncomputable abbrev pMap : totalX ⟶ totalY :=
  lift (𝟙 totalX) (SSet.const coherentIso.x₀)

private noncomputable abbrev qY : totalY ⟶ hornBase ⊗ hornBase :=
  fst totalX coherentIso.{0} ≫ qX

private theorem pMap_comp_qY : pMap ≫ qY = qX := by
  rw [pMap, qY, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]

private theorem hasLift_comp_of_rlp_mono {A B U V Z : SSet.{0}} {i : A ⟶ B} [Mono i]
    {r : U ⟶ V} (hr : (monomorphisms SSet.{0}).rlp r) {g : V ⟶ Z}
    {a : A ⟶ U} {f : B ⟶ Z} (sq : CommSq a i (r ≫ g) f)
    {sq' : CommSq (a ≫ r) i g f} (hg : sq'.HasLift) : sq.HasLift := by
  obtain ⟨l₁⟩ := hg.exists_lift
  have hsq₂ : CommSq a i r l₁.l := ⟨l₁.fac_left.symm⟩
  obtain ⟨l₂⟩ := ((hr i (monomorphisms.infer_property i)).sq_hasLift hsq₂).exists_lift
  exact CommSq.HasLift.mk'
    ⟨l₂.l, l₂.fac_left, by rw [← Category.assoc, l₂.fac_right, l₁.fac_right]⟩

private theorem isBifibration_qX : IsBifibration qX :=
  (isBifibration_arrowEndpoint (Δ[2] : SSet.{0})).of_isPullback
    (IsPullback.of_hasPullback arrProj baseInclusion)

private theorem isBifibration_qY : IsBifibration qY := by
  have hr := coherentIso.rlp_cylinder_fst totalX
  have hInner : InnerFibration qY := by
    rw [innerFibration_iff]
    rintro A B i hi
    have : Mono i := innerHornInclusions_le_monomorphisms i hi
    constructor
    intro a f sq
    have := isBifibration_qX.innerFibration
    have sq' : CommSq (a ≫ fst totalX coherentIso.{0}) i qX f :=
      ⟨by rw [Category.assoc]; exact sq.w⟩
    exact hasLift_comp_of_rlp_mono hr sq ((mem_innerFibrations qX i hi).sq_hasLift sq')
  refine ⟨hInner, fun n a f sq hf ↦ ?_, fun n a f sq hf ↦ ?_⟩
  · have sq' : CommSq (a ≫ fst totalX coherentIso.{0}) (horn (n + 1) 0).ι qX f :=
      ⟨by rw [Category.assoc]; exact sq.w⟩
    exact hasLift_comp_of_rlp_mono hr sq (isBifibration_qX.2.1 n sq' hf)
  · have sq' : CommSq (a ≫ fst totalX coherentIso.{0}) (horn (n + 1) (Fin.last (n + 1))).ι qX f :=
      ⟨by rw [Category.assoc]; exact sq.w⟩
    exact hasLift_comp_of_rlp_mono hr sq (isBifibration_qX.2.2 n sq' hf)

private def hornVertex (k : Fin 3) : hornBase _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm k, by
    rw [SSet.mem_horn_iff_notMem_range]
    obtain ⟨j, hj1, hjk⟩ : ∃ j : Fin 3, j ≠ 1 ∧ j ≠ k := by
      fin_cases k
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
    refine ⟨j, hj1, ?_⟩
    rintro ⟨i, hi⟩
    fin_cases i
    exact hjk.symm hi⟩

private theorem not_quasicategory_hornBase : ¬ hornBase.Quasicategory := by
  intro hQ
  obtain ⟨l, hl⟩ := Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide)
    (𝟙 hornBase)
  have hmem := (l.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).2
  rw [SSet.mem_horn_iff_notMem_range] at hmem
  obtain ⟨j, _, hrange⟩ := hmem
  have hcomp : (horn 2 1).ι ≫ l ≫ (horn 2 1).ι = (horn 2 1).ι := by
    rw [← Category.assoc, ← hl, Category.id_comp]
  have hvertex (k : Fin 3) :
      ((l ≫ (horn 2 1).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)) =
        stdSimplex.obj₀Equiv.symm k := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) (hornVertex k)
    simpa [hornVertex] using h
  have hmap : ((l ≫ (horn 2 1).ι).app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))) =
      stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := by
    apply stdSimplex.ext
    intro k
    have hnat : (l ≫ (horn 2 1).ι).app (op ⦋0⦌)
        ((Δ[2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))) =
        (Δ[2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
          ((l ≫ (horn 2 1).ι).app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))) :=
      ConcreteCategory.congr_hom
        ((l ≫ (horn 2 1).ι).naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
    have harg : (Δ[2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = stdSimplex.obj₀Equiv.symm k := by
      apply stdSimplex.ext
      intro i
      fin_cases i
      rfl
    rw [harg] at hnat
    have hval := congrArg (fun x ↦ (stdSimplex.obj₀Equiv x : Fin 3)) (hnat.symm.trans (hvertex k))
    exact hval
  have hval : (l.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).1 =
      stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := hmap
  rw [hval] at hrange
  exact hrange ⟨j, rfl⟩

-- Genuine non-constant moving example for HTT Proposition 2.4.7.6 over Λ[2, 1] ⊗ Λ[2, 1]:
-- 1. The base Λ[2, 1] is NOT a quasicategory.
-- 2. The fibers genuinely vary: nonempty over (2, 0), empty over (0, 2).
-- 3. `pMap` is NOT surjective on vertices (hence not an isomorphism).
-- 4. `categoricalEquivalence_of_bifibration_vertexFibers` proves `pMap` is a categorical equivalence.
example :
    ¬ hornBase.Quasicategory ∧
    Nonempty ((pullback qX (lift (SSet.const (hornVertex 2) : (Δ[0] : SSet.{0}) ⟶ hornBase)
      (SSet.const (hornVertex 0)))) _⦋0⦌) ∧
    IsEmpty ((pullback qX (lift (SSet.const (hornVertex 0) : (Δ[0] : SSet.{0}) ⟶ hornBase)
      (SSet.const (hornVertex 2)))) _⦋0⦌) ∧
    ¬ Function.Surjective (pMap.app (op ⦋0⦌)) ∧
    SimplicialMap.IsCategoricalEquivalence pMap := by
  have hpq : IsBifibration (pMap ≫ qY) := by
    rw [pMap_comp_qY]
    exact isBifibration_qX
  -- Construct an explicit arrow 0 ⟶ 2 in Δ[2] lying over (2, 0) in Λ[2, 1] ⊗ Λ[2, 1].
  let edge02 : (Δ[1] : SSet.{0}) ⟶ (Δ[2] : SSet.{0}) :=
    stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide))
  let arr02 : (Δ[0] : SSet.{0}) ⟶ (ihom (Δ[1] : SSet.{0})).obj (Δ[2] : SSet.{0}) :=
    MonoidalClosed.curry (fst (Δ[1] : SSet.{0}) (Δ[0] : SSet.{0}) ≫ edge02)
  have harr02_end (i : Fin 2) :
      arr02 ≫ arrowEndpoint (Δ[2] : SSet.{0}) i =
        SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ edge02 := by
    dsimp only [arr02]
    rw [curry_arrowEndpoint]
    simp [leftCylinderEndpoint]
  have hv20 : arr02 ≫ arrProj =
      lift (SSet.const (hornVertex 2) : (Δ[0] : SSet.{0}) ⟶ hornBase)
        (SSet.const (hornVertex 0)) ≫ baseInclusion := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, harr02_end 1,
        Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, harr02_end 0,
        Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i
      rfl
  let x20 : (Δ[0] : SSet.{0}) ⟶ totalX :=
    pullback.lift arr02
      (lift (SSet.const (hornVertex 2) : (Δ[0] : SSet.{0}) ⟶ hornBase)
        (SSet.const (hornVertex 0))) hv20
  have hNonempty : Nonempty ((pullback qX
      (lift (SSet.const (hornVertex 2) : (Δ[0] : SSet.{0}) ⟶ hornBase)
        (SSet.const (hornVertex 0)))) _⦋0⦌) :=
    ⟨SSet.yonedaEquiv (pullback.lift x20 (𝟙 _) (by simp [x20, qX]))⟩
  have hEmpty : IsEmpty ((pullback qX
      (lift (SSet.const (hornVertex 0) : (Δ[0] : SSet.{0}) ⟶ hornBase)
        (SSet.const (hornVertex 2)))) _⦋0⦌) := by
    refine ⟨fun u ↦ ?_⟩
    let v02 : (Δ[0] : SSet.{0}) ⟶ hornBase ⊗ hornBase :=
      lift (SSet.const (hornVertex 0)) (SSet.const (hornVertex 2))
    let pt : (Δ[0] : SSet.{0}) ⟶ pullback qX v02 := SSet.const u
    let arr : (Δ[0] : SSet.{0}) ⟶ (ihom (Δ[1] : SSet.{0})).obj (Δ[2] : SSet.{0}) :=
      pt ≫ pullback.fst _ _ ≫ pullback.fst arrProj baseInclusion
    let e : (Δ[1] : SSet.{0}) ⟶ (Δ[2] : SSet.{0}) :=
      lift (𝟙 (Δ[1] : SSet.{0})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) ≫
        MonoidalClosed.uncurry arr
    have hEnd (i : Fin 2) :
        SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ e =
          arr ≫ arrowEndpoint (Δ[2] : SSet.{0}) i := by
      have hCurry := curry_arrowEndpoint i (MonoidalClosed.uncurry arr)
      rw [MonoidalClosed.curry_uncurry] at hCurry
      rw [hCurry]
      dsimp only [e]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hArrProj : arr ≫ arrProj = v02 ≫ baseInclusion := by
      dsimp only [arr]
      rw [Category.assoc, Category.assoc, pullback.condition]
      have hqStep : pullback.fst qX v02 ≫ pullback.snd arrProj baseInclusion =
          pullback.snd qX v02 ≫ v02 := pullback.condition
      rw [← Category.assoc (pullback.fst qX v02), hqStep, Category.assoc, ← Category.assoc pt]
      have hId : pt ≫ pullback.snd qX v02 = 𝟙 (Δ[0] : SSet.{0}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hId, Category.id_comp]
    have hSrc : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ e =
        SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
      rw [hEnd 0]
      have h := congrArg (· ≫ snd (Δ[2] : SSet.{0}) (Δ[2] : SSet.{0})) hArrProj
      simp only [Category.assoc, arrProj, baseInclusion, v02, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd_assoc] at h
      rw [h, SSet.const_comp]
      rfl
    have hTgt : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ e =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [hEnd 1]
      have h := congrArg (· ≫ fst (Δ[2] : SSet.{0}) (Δ[2] : SSet.{0})) hArrProj
      simp only [Category.assoc, arrProj, baseInclusion, v02, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst_assoc] at h
      rw [h, SSet.const_comp]
      rfl
    have hMono : (stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom 0 ≤
        (stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom 1 :=
      (stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
    have hEval (i : Fin 2) :
        (stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom i =
          stdSimplex.obj₀Equiv (SSet.yonedaEquiv
            ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ e)) := by
      have hConst : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro j
        fin_cases j
        rfl
      have hcomp : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ e) =
          e.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))) :=
        SSet.yonedaEquiv_comp _ _
      rw [hConst, hcomp]
      have hnat := ConcreteCategory.congr_hom (e.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have h1 : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) =
          (Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
        apply stdSimplex.ext
        intro j
        fin_cases j
        rfl
      rw [h1]
      change _ = stdSimplex.obj₀Equiv
        ((e.app (op ⦋0⦌)) ((Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))
      rw [show (e.app (op ⦋0⦌)) ((Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
          (Δ[2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
            (e.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) from hnat]
      rfl
    have h0 : (stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom 0 = (2 : Fin 3) := by
      rw [hEval 0, hSrc, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    have h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom 1 = (0 : Fin 3) := by
      rw [hEval 1, hTgt, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    rw [h0, h1] at hMono
    exact absurd hMono (by decide)
  have hNotSurj : ¬ Function.Surjective (pMap.app (op ⦋0⦌)) := by
    intro hSurj
    let yTarget : (Δ[0] : SSet.{0}) ⟶ totalY := lift x20 (SSet.const coherentIso.x₁)
    obtain ⟨v, hv⟩ := hSurj (SSet.yonedaEquiv yTarget)
    have hEq : (SSet.const v : (Δ[0] : SSet.{0}) ⟶ totalX) ≫ pMap = yTarget := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact hv
    have hSnd := congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ snd totalX coherentIso.{0})) hEq
    simp only [Category.assoc, pMap, yTarget, CartesianMonoidalCategory.lift_snd, SSet.comp_const,
      SSet.yonedaEquiv_const] at hSnd
    exact Bool.false_ne_true (congrArg (fun z : coherentIso.{0} _⦋0⦌ ↦
      WalkingIso.equivBool (z.obj 0)) hSnd)
  have hCatEq : SimplicialMap.IsCategoricalEquivalence pMap := by
    apply categoricalEquivalence_of_bifibration_vertexFibers pMap qY hpq isBifibration_qY
    intro s t
    let v : (Δ[0] : SSet.{0}) ⟶ hornBase ⊗ hornBase :=
      lift (SSet.const s : (Δ[0] : SSet.{0}) ⟶ hornBase) (SSet.const t)
    let : (pullback (pMap ≫ qY) v).KanComplex := hpq.kanComplex_vertexFiber s t
    let : (pullback qY v).KanComplex := isBifibration_qY.kanComplex_vertexFiber s t
    apply (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    let r : totalY ⟶ totalX := fst totalX coherentIso.{0}
    let rv : pullback qY v ⟶ pullback (pMap ≫ qY) v :=
      baseChangeMap (r := r) (q := pMap ≫ qY) (p := qY) (by rw [pMap_comp_qY]) v
    have hComp : baseChangeMap (r := pMap) (q := qY) (p := pMap ≫ qY) rfl v ≫ rv = 𝟙 _ := by
      apply pullback.hom_ext
      · have h₁ : baseChangeMap (r := pMap) (q := qY) (p := pMap ≫ qY) rfl v ≫ pullback.fst qY v =
            pullback.fst (pMap ≫ qY) v ≫ pMap := baseChangeMap_fst rfl v
        have h₂ : rv ≫ pullback.fst (pMap ≫ qY) v = pullback.fst qY v ≫ r :=
          baseChangeMap_fst _ v
        calc
          (baseChangeMap (r := pMap) (q := qY) (p := pMap ≫ qY) rfl v ≫ rv) ≫
              pullback.fst (pMap ≫ qY) v
            = baseChangeMap (r := pMap) (q := qY) (p := pMap ≫ qY) rfl v ≫
                (pullback.fst qY v ≫ r) := by rw [Category.assoc, h₂]
          _ = (baseChangeMap (r := pMap) (q := qY) (p := pMap ≫ qY) rfl v ≫
                pullback.fst qY v) ≫ r := (Category.assoc _ _ _).symm
          _ = (pullback.fst (pMap ≫ qY) v ≫ pMap) ≫ r := by rw [h₁]
          _ = pullback.fst (pMap ≫ qY) v ≫ (pMap ≫ r) := Category.assoc _ _ _
          _ = pullback.fst (pMap ≫ qY) v := by
                change pullback.fst (pMap ≫ qY) v ≫ pMap ≫ fst totalX coherentIso.{0} = _
                rw [pMap, CartesianMonoidalCategory.lift_fst, Category.comp_id]
          _ = 𝟙 _ ≫ pullback.fst (pMap ≫ qY) v := (Category.id_comp _).symm
      · simp only [Category.assoc, rv, baseChangeMap_snd, Category.id_comp]
    have hPbR : IsPullback rv (pullback.fst qY v) (pullback.fst (pMap ≫ qY) v) r :=
      (isPullback_baseChangeMap (r := r) (q := pMap ≫ qY) (p := qY)
        (by rw [pMap_comp_qY]) v).flip
    have hRlpRv : (monomorphisms SSet.{0}).rlp rv :=
      (monomorphisms SSet.{0}).rlp.of_isPullback hPbR.flip (coherentIso.rlp_cylinder_fst totalX)
    exact categoricalEquivalences.of_postcomp _ rv
      (categoricalEquivalence_of_rlp_monomorphisms hRlpRv)
      (by rw [hComp]; exact categoricalEquivalences.id_mem _)
  exact ⟨not_quasicategory_hornBase, hNonempty, hEmpty, hNotSurj, hCatEq⟩

-- Counterexample: without fiberwise homotopy equivalences, a map of bifibrations need not be a
-- categorical equivalence.
example :
    ∃ (X Y S T : SSet.{0}) (p : X ⟶ Y) (q : Y ⟶ S ⊗ T),
      IsBifibration (p ≫ q) ∧ IsBifibration q ∧ ¬ SimplicialMap.IsCategoricalEquivalence p := by
  let S : SSet.{0} := Δ[1]
  let T : SSet.{0} := Δ[1]
  let X : SSet.{0} := ∂Δ[0]
  let Y : SSet.{0} := S ⊗ T
  let q : Y ⟶ S ⊗ T := 𝟙 (S ⊗ T)
  let p : X ⟶ Y := (boundary.{0} 0).ι ≫
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ S)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have hEmpty (n : SimplexCategoryᵒᵖ) (x : X.obj n) : False := by
    obtain ⟨_, hx⟩ := x
    rw [boundary_zero] at hx
    exact hx
  have hLiftHorn (n : ℕ) (k : Fin (n + 2)) (f : X ⟶ S ⊗ T) :
      HasLiftingProperty (horn (n + 1) k).ι f := by
    obtain ⟨j, hj⟩ := exists_ne k
    exact ⟨fun {a _} _ ↦ (hEmpty _ (a.app _ (horn.face k j hj))).elim⟩
  have hBifX : IsBifibration (p ≫ q) := by
    refine ⟨?_, fun n _ _ sq _ ↦ (hLiftHorn n 0 _).sq_hasLift sq,
      fun n _ _ sq _ ↦ (hLiftHorn n (Fin.last (n + 1)) _).sq_hasLift sq⟩
    rw [innerFibration_iff]
    rintro A B i @⟨m, k, _, _⟩
    exact hLiftHorn (m + 1) k _
  have hBifY : IsBifibration q := by
    refine ⟨(innerFibration_iff _).2 (innerFibrations.id_mem _),
      fun _ _ f sq _ ↦ CommSq.HasLift.mk'
        ⟨f, sq.w.symm.trans (Category.comp_id _), Category.comp_id f⟩,
      fun _ _ f sq _ ↦ CommSq.HasLift.mk'
        ⟨f, sq.w.symm.trans (Category.comp_id _), Category.comp_id f⟩⟩
  refine ⟨X, Y, S, T, p, q, hBifX, hBifY, fun hEq ↦ ?_⟩
  have := hEq.isEquivalence_mapHomotopyCategory
  let y₀ : Y _⦋0⦌ := SSet.yonedaEquiv
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ S)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨a, _⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory p)
    (SSet.HomotopyCategory.mk y₀)
  induction a using SSet.HomotopyCategory.rec with
  | mk x => exact hEmpty (op ⦋0⦌) x
