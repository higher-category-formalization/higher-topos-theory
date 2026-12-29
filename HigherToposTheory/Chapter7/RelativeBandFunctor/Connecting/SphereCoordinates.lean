module

import all HigherToposTheory.Chapter6.SpacesRelativeHomotopyExactness
import all HigherToposTheory.Chapter6.SpacesArrowExactnessModel
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.OriginalHemisphereKanExactness
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import all HigherToposTheory.Chapter6.RelativeHomotopyKanBoundary
import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.SimplicialHomotopyGroup
noncomputable section
variable {E B : SSet.{u}} {p : E ⟶ B} {e : E _⦋0⦌} {b : B _⦋0⦌} {n : ℕ}

theorem hornForm {β : B.PtSimplex (n+1) b} (φ : BoundaryLift p e β) :
    ∃ L : (Λ[n+2, 0] : SSet.{u}) ⟶ E,
      (horn.ι 0 (Fin.last (n+2)) (by simp) ≫ L = φ.map) ∧
      ∀ j : Fin (n+2), ∀ hj : j.castSucc ≠ 0, horn.ι 0 j.castSucc hj ≫ L = SSet.const e := by
  let r (j : Fin (n+3)) (_ : j ≠ 0) : Δ[n+1] ⟶ E :=
    if j = Fin.last (n+2) then φ.map else SSet.const e
  have hr : horn.IsCompatible r := by
    intro j k hj _ hjk
    simp only [r, ite_eq_right (Fin.ne_last_of_lt hjk), SSet.comp_const]
    split
    · exact (φ.δ_map _ (Fin.castPred_ne_zero _ hj)).symm
    · rw [SSet.comp_const]
  refine ⟨hr.desc, ?_, fun j hj => ?_⟩
  · rw [hr.ι_desc]; simp [r]
  · rw [hr.ι_desc]; simp [r]

theorem lowerFace (j : Fin (n+2)) :
    boundary.ι j ≫ equatorLower n ≫ (prefixPointJoinBoundaryIso (n+1)).hom =
    stdSimplex.δ 0 ≫ horn.ι 0 j.succ (Fin.succ_ne_zero j) := by
  rw [← cancel_mono (horn (n+2) 0).ι, Category.assoc, Category.assoc,
    prefixPointJoinBoundaryIso_hom_ι, ← prefixPointJoinBoundaryToBoundary_ι,
    ← Category.assoc (equatorLower n)]
  change boundary.ι j ≫ (equatorLower n ≫ lowerSphere n) ≫ _ = _
  rw [(isPushout_hemispheres n).w, Category.assoc, ← Category.assoc,
    equatorUpper, boundary.ι_ι, upperSphere, boundary.ι_ι, Category.assoc, horn.ι_ι,
    stdSimplex.δ_comp_δ (Fin.zero_le j)]
  rfl

theorem hornFace (j : Fin (n+3)) (hj : j ≠ 0) :
    horn.ι 0 j hj ≫ (prefixPointJoinBoundaryIso (n+1)).inv ≫ lowerSphere n = boundary.ι j := by
  rw [← cancel_mono (boundary (n+2)).ι, Category.assoc, Category.assoc,
    lowerSphere, prefixPointJoinBoundaryToBoundary_ι, ← prefixPointJoinBoundaryIso_hom_ι,
    Iso.inv_hom_id_assoc, horn.ι_ι, boundary.ι_ι]

theorem hemisphereRepresentative [Fibration p] [KanComplex B] (he : p.app _ e = b)
    (a : SimplicialHomotopyGroup B (n+1) b) :
    ∃ (S : Sphere n ⟶ B) (L : Lower n ⟶ E) (V : Equator n ⟶ (fiber p b : SSet.{u}))
      (hs : S.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = b)
      (hv : V.app (op ⦋0⦌) (boundaryLastVertex n) = fiberPt he),
      sphereClass S hs = a ∧ L ≫ p = lowerSphere n ≫ S ∧
      upperSphere n ≫ S = SSet.const b ∧ equatorLower n ≫ L = V ≫ (fiber p b).ι ∧
      sphereClass V hv = boundaryMap he a := by
  induction a using induction_on with | h β => ?_
  obtain ⟨φ⟩ := BoundaryLift.nonempty (p := p) he (e := e) β
  obtain ⟨H,hLast,hOther⟩ := hornForm φ
  obtain ⟨s,sl,so⟩ := exists_pointedSphereMap β
  obtain ⟨v,vl,vo⟩ := exists_pointedSphereMap (φ.face he)
  refine ⟨pointedSphereMap s, (prefixPointJoinBoundaryIso (n+1)).hom ≫ H, pointedSphereMap v,
    pointedSphereMap_app s, pointedSphereMap_app v, sphereClass_eq_mk _ sl so, ?_, ?_, ?_, ?_⟩
  · rw [← cancel_epi (prefixPointJoinBoundaryIso (n+1)).inv, ← Category.assoc,
      Iso.inv_hom_id_assoc]
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, ← Category.assoc (prefixPointJoinBoundaryIso (n+1)).inv,
      ← Category.assoc (horn.ι 0 j hj) _ (pointedSphereMap s), hornFace]
    cases j using Fin.lastCases with
    | last => rw [hLast, φ.comp, sl]
    | cast j => rw [hOther j hj, SSet.const_comp, he, so]
  · exact so 0
  · ext j : 1
    rw [← Category.assoc (equatorLower n), ← Category.assoc, lowerFace, Category.assoc, ← Category.assoc (boundary.ι j)]
    cases j using Fin.lastCases with
    | last =>
      rw [vl, BoundaryLift.face_map_ι]
      exact congrArg (stdSimplex.δ 0 ≫ ·) hLast
    | cast j =>
      have h0 := hOther j.succ (by simp)
      rw [vo, SSet.const_comp]
      exact (congrArg (stdSimplex.δ 0 ≫ ·) h0).trans (SSet.comp_const _ _)
  · rw [boundaryMap_mk he φ]
    exact sphereClass_eq_mk _ vl vo

open MonoidalClosed

def nameMap {K X : SSet.{u}} (a : K ⟶ X) : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj X :=
  SSet.const (functionSpaceVertexEquiv K X a)

theorem namePre {K T X : SSet.{u}} (a : K ⟶ X) (r : T ⟶ K) :
    nameMap a ≫ (MonoidalClosed.pre r).app X = nameMap (r ≫ a) := by
  rw [nameMap, SSet.const_comp, functionSpaceVertexEquiv_pre, nameMap]

theorem namePost {K X Y : SSet.{u}} (a : K ⟶ X) (r : X ⟶ Y) :
    nameMap a ≫ (ihom K).map r = nameMap (a ≫ r) := by
  rw [nameMap, SSet.const_comp, functionSpaceVertexEquiv_post, nameMap]

def HemisphereGraph [Fibration p] [KanComplex B] (he : p.app _ e = b)
    (a : SimplicialHomotopyGroup B (n+1) b)
    (d : SimplicialHomotopyGroup (fiber p b : SSet.{u}) n (fiberPt he)) : Prop :=
  let q := stdSimplex.isTerminalObj₀.from B
  ∃ (S : Sphere n ⟶ B) (V : Equator n ⟶ (fiber p b : SSet.{u}))
    (hs : S.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = b)
    (hv : V.app (op ⦋0⦌) (boundaryLastVertex n) = fiberPt he)
    (U : (Δ[0] : SSet.{u}) ⟶ liftedSphere p q n)
    (T : (Δ[0] : SSet.{u}) ⟶ relativeCotensor p (Equator n)),
    sphereClass S hs = a ∧ sphereClass V hv = d ∧
    U ≫ pullback.snd _ _ ≫ pullback.fst _ _ = nameMap S ∧
    T ≫ pullback.fst _ _ = nameMap (V ≫ (fiber p b).ι) ∧
    U ≫ liftedSphereLastEvaluation p q n = nameMap (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E) ∧
    U ≫ restrictionOver p q n = T ≫ targetComparisonOver p q n

theorem realizesBoundary [Fibration p] [KanComplex B] (he : p.app _ e = b)
    (a : SimplicialHomotopyGroup B (n+1) b) : HemisphereGraph he a (boundaryMap he a) := by
  obtain ⟨S,L,V,hs,hv,ha,hL,hU,hV,hd⟩ := hemisphereRepresentative he a
  let q := stdSimplex.isTerminalObj₀.from B
  let b₀ : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
  let R : (Δ[0] : SSet.{u}) ⟶ relativeCotensor q (Sphere n) :=
    pullback.lift (nameMap S) (nameMap (b₀ ≫ q)) (by
      rw [namePost, constantFamily, namePre]
      exact congrArg nameMap (stdSimplex.isTerminalObj₀.hom_ext _ _))
  let U : (Δ[0] : SSet.{u}) ⟶ liftedSphere p q n :=
    pullback.lift (nameMap L) R (by
      rw [namePost, hL, ← Category.assoc, show R ≫ pullback.fst _ _ = nameMap S from
        pullback.lift_fst _ _ _, namePre])
  let T : (Δ[0] : SSet.{u}) ⟶ relativeCotensor p (Equator n) :=
    pullback.lift (nameMap (V ≫ (fiber p b).ι)) (nameMap b₀) (by
      rw [namePost, Category.assoc, fiber_ι_comp, SSet.comp_const, constantFamily, namePre,
        show b₀ = SSet.const b from rfl, SSet.comp_const])
  dsimp only [HemisphereGraph]
  refine ⟨S,V,hs,hv,U,T,ha,hd,?_,?_,?_,?_⟩
  · simp only [q,U,R,pullback.lift_snd_assoc,pullback.lift_fst]
  · exact pullback.lift_fst _ _ _
  · simp only [q,U,liftedSphereLastEvaluation,pullback.lift_fst_assoc,pointEvaluation,namePre]
    rw [lowerPoint,Category.assoc,hV,← Category.assoc,SSet.const_comp,hv,SSet.const_comp]
    rfl
  · apply pullback.hom_ext
    · simp only [q,Category.assoc,restrictionOver,targetComparisonOver,pullback.lift_fst,
        U,T,pullback.lift_fst_assoc,namePre,hV]
    · apply pullback.hom_ext
      · simp only [q,Category.assoc,restrictionOver,targetComparisonOver,relativeCotensorRestrict,
          relativeCotensorPoint,pullback.lift_snd_assoc,pullback.lift_fst,
          U,T,R,pullback.lift_fst_assoc,namePre,hU,constantFamily,b₀,SSet.comp_const]
      · simp only [q,Category.assoc,restrictionOver,targetComparisonOver,relativeCotensorRestrict,
          relativeCotensorPoint,pullback.lift_snd_assoc,pullback.lift_snd,U,T,R,namePost]

theorem hemisphereProduct [Fibration p] [KanComplex B] (he : p.app _ e = b)
    (a a' : SimplicialHomotopyGroup B (n+2) b) :
    HemisphereGraph he (a * a') (boundaryMap he a * boundaryMap he a') := by
  rw [← boundaryMap_mul he]
  exact realizesBoundary he _

theorem hemisphereUnique [Fibration p] [KanComplex B] (he : p.app _ e = b)
    (D : SimplicialHomotopyGroup B (n+2) b →
      SimplicialHomotopyGroup (fiber p b : SSet.{u}) (n+1) (fiberPt he))
    (hD : ∀ a d, HemisphereGraph he a d → D a = d) :
    D = boundaryMap he ∧ ∀ a a', D (a * a') = D a * D a' := by
  have h : D = boundaryMap he := funext fun a => hD _ _ (realizesBoundary he a)
  exact ⟨h, by rw [h]; exact boundaryMap_mul he⟩

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory
abbrev Vtx (X : SSet.{u}) := (Δ[0] : SSet.{u}) ⟶ X

def cls {X : SSet.{u}} (v : Vtx X) := π₀.mk (SSet.yonedaEquiv v)
theorem cls_map {X Y : SSet.{u}} (v : Vtx X) (f : X ⟶ Y) :
    cls (v ≫ f) = mapπ₀ f (cls v) := by
  rw [cls, cls, SSet.yonedaEquiv_comp, mapπ₀_mk]

def atPt {X Z : SSet.{u}} {r : X ⟶ Z} {a : Vtx Z} {v : Vtx X}
    (h : v ≫ r = a) : Vtx (pullback r a) :=
  pullback.lift v (𝟙 _) (by rw [h, Category.id_comp])

theorem atPt_map {Z : SSet.{u}} {X Y : Over Z} (f : X ⟶ Y)
    {a : Vtx Z} {v : Vtx X.left} {w : Vtx Y.left}
    (hv : v ≫ X.hom = a) (hw : w ≫ Y.hom = a) (e : v ≫ f.left = w) :
    mapπ₀ (((Over.pullback a).map f).left) (cls (atPt hv)) = cls (atPt hw) := by
  rw [← cls_map]
  apply congrArg cls
  apply pullback.hom_ext
  · simp [atPt, e]
  · simp [atPt]

theorem nameEval {X : SSet.{u}} (x : X _⦋0⦌) :
    nameMap (SSet.const x : Vtx X) ≫ (pointCotensorNatIso.app X).hom = SSet.const x := by
  rw [nameMap, SSet.const_comp, show (pointCotensorNatIso.app X).hom =
    evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X from pointCotensorNatIso_hom_app X,
    evalAtVertex_app_functionSpaceVertexEquiv]
  simp

theorem pointedEval {X : SSet.{u}} (x : X _⦋0⦌) (k : ℕ) :
    (pointedSpheres X k x).ι ≫ pointEvaluation (SSet.const (boundaryLastVertex k)) X =
      stdSimplex.isTerminalObj₀.from _ ≫ nameMap (SSet.const x : Vtx X) := by
  rw [← cancel_mono (pointCotensorNatIso.app X).hom, Category.assoc, Category.assoc,
    nameEval, pointEvaluation, pre_const_comp_pointCotensor, fiber_ι_comp, SSet.comp_const]

theorem pointedCls {X : SSet.{u}} [X.KanComplex] {x : X _⦋0⦌}
    {S : (∂Δ[n+1] : SSet.{u}) ⟶ X} (hs : S.app (op ⦋0⦌) (boundaryLastVertex n) = x) :
    ∃ v : Vtx (pointedSpheres X n x : SSet.{u}), v ≫ (pointedSpheres X n x).ι = nameMap S ∧
      cls v = equivPointedSpheres X n x (sphereClass S hs) := by
  refine ⟨SSet.const (sphereVertex S hs), ?_, ?_⟩
  · rw [SSet.const_comp]; rfl
  · rw [cls, SSet.yonedaEquiv_const, sphereClass, Equiv.apply_symm_apply]

abbrev named {X : SSet.{u}} (x : X _⦋0⦌) := nameMap (SSet.const x : Vtx X)

theorem relBase {A K : SSet.{u}} {k : K _⦋0⦌}
    (v : A ⟶ relativeCotensor p K) (l : A ⟶ (Δ[0] : SSet.{u}))
    (hv : v ≫ relativeEvaluation p (SSet.const k) = l ≫ named e) (he : p.app _ e = b) :
    v ≫ pullback.snd _ _ = l ≫ named b := by
  have h := congrArg (· ≫ (ihom (Δ[0] : SSet.{u})).map p) hv
  simp only [relativeEvaluation,pointEvaluation,Category.assoc,← (MonoidalClosed.pre _).naturality p,
    pullback.condition_assoc, constantFamily_pointEvaluation,Category.comp_id,
    named,namePost,SSet.const_comp,he] at h
  exact h

theorem decode {A : SSet.{u}} (he : p.app _ e = b)
    (v : A ⟶ relativeCotensor p (Equator n)) (l : A ⟶ (Δ[0] : SSet.{u}))
    (hv : v ≫ relativeEvaluation p (SSet.const (boundaryLastVertex n)) = l ≫ named e) :
    ∃ d : A ⟶ (pointedSpheres (fiber p b : SSet.{u}) n (fiberPt he) : SSet.{u}),
      d ≫ (pointedSpheres _ n (fiberPt he)).ι ≫ (ihom (Equator n)).map (fiber p b).ι =
        v ≫ pullback.fst _ _ := by
  let sq := (isPullback_fiber p b).map (ihom (Equator n))
  have w : (v ≫ pullback.fst _ _) ≫ (ihom (Equator n)).map p =
      (l ≫ nameMap (stdSimplex.isTerminalObj₀.from (Equator n))) ≫
        (ihom (Equator n)).map (SSet.const b : Vtx B) := by
    rw [Category.assoc,pullback.condition,← Category.assoc,relBase v l hv he,
      Category.assoc,Category.assoc,namePost,named,constantFamily,namePre]
  let d := sq.lift _ _ w
  have hd : d ≫ (ihom (Equator n)).map (fiber p b).ι = v ≫ pullback.fst _ _ :=
    sq.lift_fst _ _ w
  have hp : d ≫ evalAtVertex (boundaryLastVertex n) _ = SSet.const (fiberPt he) := by
    rw [← cancel_mono (fiber p b).ι,Category.assoc,← ihom_map_comp_evalAtVertex,
      ← Category.assoc,hd,← pre_const_comp_pointCotensor,Category.assoc,
      ← Category.assoc (pullback.fst _ _),← Category.assoc v]
    change (v ≫ relativeEvaluation p (SSet.const (boundaryLastVertex n))) ≫ _ = _
    rw [hv,Category.assoc,named,nameEval,SSet.comp_const,SSet.const_comp]
    rfl
  exact ⟨liftFiber _ _ d hp, by rw [← Category.assoc,liftFiber_ι, hd]⟩

theorem encodeStrict (he : p.app _ e = b) (n : ℕ) :
    let q := stdSimplex.isTerminalObj₀.from B
    let Y := (Over.pullback p).obj (Over.mk (normalizedSphereEvaluation q n))
    ∃ f : (pointedSpheres B (n+1) b : SSet.{u}) ⟶ pullback Y.hom (SSet.const e : Vtx E),
      f ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
        (pointedSpheres B (n+1) b).ι := by
  intro q Y
  let A := (pointedSpheres B (n+1) b : SSet.{u})
  let l := stdSimplex.isTerminalObj₀.from A
  let s := (pointedSpheres B (n+1) b).ι
  let r : A ⟶ relativeCotensor q (Sphere n) :=
    pullback.lift s (l ≫ nameMap ((SSet.const b : Vtx B) ≫ q)) (by
      apply MonoidalClosed.uncurry_injective
      exact stdSimplex.isTerminalObj₀.hom_ext _ _)
  let j : A ⟶ pullback (normalizedSphereEvaluation q n) p :=
    pullback.lift r (l ≫ SSet.const e) (by
      rw [normalizedSphereEvaluation,sphereLastEvaluation,relativeEvaluation,← Category.assoc,
        ← Category.assoc,show r ≫ pullback.fst _ _ = s from pullback.lift_fst _ _ _,
        show s ≫ pointEvaluation (SSet.const (boundaryLastVertex (n+1))) B = l ≫ named b from
          pointedEval b _,Category.assoc,Category.assoc,named,show nameMap (SSet.const b : Vtx B) ≫ pointCotensorNatIso.hom.app B = SSet.const b from nameEval b,SSet.const_comp,he])
  refine ⟨pullback.lift j l (show j ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _), ?_⟩
  simp only [Y,Over.pullback_obj_hom,Over.mk_hom,pullback.lift_fst_assoc,pullback.lift_fst,j,r,s]

abbrev srcStrict (p : E ⟶ B) (n : ℕ) :=
  (Over.pullback p).obj
    (Over.mk (normalizedSphereEvaluation (stdSimplex.isTerminalObj₀.from B) n))

abbrev strictCoord (p : E ⟶ B) (n : ℕ) (e : E _⦋0⦌) :
    pullback (srcStrict p n).hom (SSet.const e : Vtx E) ⟶ (ihom (Sphere n)).obj B :=
  pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _

theorem strictExt {v w : Vtx (pullback (srcStrict p n).hom (SSet.const e : Vtx E))}
    (h : v ≫ strictCoord p n e = w ≫ strictCoord p n e) : v = w := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa only [Category.assoc,strictCoord] using h
      · apply uncurry_injective
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc,Category.assoc]
      change v ≫ pullback.fst _ _ ≫ (srcStrict p n).hom = w ≫ pullback.fst _ _ ≫ (srcStrict p n).hom
      rw [pullback.condition]
      rw [← Category.assoc,← Category.assoc]
      exact congrArg (· ≫ SSet.const e) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem decodeStrict (he : p.app _ e = b) (n : ℕ) :
    ∃ r : kanFiber (strictEquatorOver p n) (SSet.const e : Vtx E) ⟶
        (pointedSpheres (fiber p b : SSet.{u}) n (fiberPt he) : SSet.{u}),
      r ≫ (pointedSpheres _ n (fiberPt he)).ι ≫ (ihom (Equator n)).map (fiber p b).ι =
        pullback.fst (strictEquatorOver p n).hom (SSet.const e : Vtx E) ≫ pullback.fst _ _ := by
  apply decode he _ (pullback.snd (strictEquatorOver p n).hom (SSet.const e : Vtx E))
  rw [← cancel_mono (pointCotensorNatIso.app E).hom, Category.assoc, Category.assoc (pullback.snd _ _), named, nameEval]
  exact pullback.condition

theorem srcClass [KanComplex B] (_he : p.app _ e = b)
    (f : (pointedSpheres B (n+1) b : SSet.{u}) ⟶ pullback (srcStrict p n).hom (SSet.const e : Vtx E))
    (hf : f ≫ strictCoord p n e = (pointedSpheres B (n+1) b).ι)
    {S : Sphere n ⟶ B} (hs : S.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = b)
    {U : Vtx (liftedSphere p (stdSimplex.isTerminalObj₀.from B) n)}
    (hu : U ≫ (strictHemisphereSourceOver p (stdSimplex.isTerminalObj₀.from B) n).hom = SSet.const e)
    (hc : U ≫ pullback.snd _ _ ≫ pullback.fst _ _ = nameMap S) :
    mapπ₀ (((Over.pullback (SSet.const e : Vtx E)).map
      (strictSourcePullbackComparison p (stdSimplex.isTerminalObj₀.from B) n)).left) (cls (atPt hu)) =
      mapπ₀ f (equivPointedSpheres B (n+1) b (sphereClass S hs)) := by
  obtain ⟨v,hv,hv'⟩ := pointedCls hs
  rw [← hv', ← cls_map, ← cls_map]
  apply congrArg cls
  apply strictExt
  rw [Category.assoc v, hf, hv]
  simp only [Over.pullback_map_left,strictCoord,Category.assoc,pullback.lift_fst_assoc,atPt,
    Over.mk_hom]
  rw [← Category.assoc (strictSourcePullbackComparison _ _ _).left,
    strictSourcePullbackComparison_sphere]
  exact hc

theorem tgtClass [Fibration p] (he : p.app _ e = b)
    (r : pullback ((strictEquatorOver p n).hom) (SSet.const e : Vtx E) ⟶ (pointedSpheres (fiber p b : SSet.{u}) n (fiberPt he) : SSet.{u}))
    (hr : r ≫ (pointedSpheres _ n (fiberPt he)).ι ≫ (ihom (Equator n)).map (fiber p b).ι =
      pullback.fst _ _ ≫ pullback.fst _ _)
    {V : Equator n ⟶ (fiber p b : SSet.{u})}
    (hv : V.app (op ⦋0⦌) (boundaryLastVertex n) = fiberPt he)
    {T : Vtx (relativeCotensor p (Equator n))}
    (ht : T ≫ (strictEquatorOver p n).hom = SSet.const e) (hc : T ≫ pullback.fst _ _ = nameMap (V ≫ (fiber p b).ι)) :
    mapπ₀ r (cls (atPt ht)) = equivPointedSpheres _ n (fiberPt he) (sphereClass V hv) := by
  obtain ⟨v,hv₀,hv'⟩ := pointedCls hv
  rw [← hv', ← cls_map]
  apply congrArg cls
  rw [← cancel_mono (pointedSpheres _ n (fiberPt he)).ι,
    ← cancel_mono ((ihom (Equator n)).map (fiber p b).ι), Category.assoc, Category.assoc,
     hr, atPt, pullback.lift_fst_assoc, hc, hv₀, namePost]

theorem kanComposite [Fibration p] [KanComplex B] (he : p.app _ e = b)
    (f : (pointedSpheres B (n+1) b : SSet.{u}) ⟶ pullback (srcStrict p n).hom (SSet.const e : Vtx E))
    (hf : f ≫ strictCoord p n e = (pointedSpheres B (n+1) b).ι)
    (r : kanFiber (strictEquatorOver p n) (SSet.const e) ⟶
        (pointedSpheres (fiber p b : SSet.{u}) n (fiberPt he) : SSet.{u}))
    (hr : r ≫ (pointedSpheres _ n (fiberPt he)).ι ≫ (ihom (Equator n)).map (fiber p b).ι =
        pullback.fst (strictEquatorOver p n).hom (SSet.const e : Vtx E) ≫ pullback.fst _ _) :
    let q := stdSimplex.isTerminalObj₀.from B
    let _ : Fibration q := (isFibrant_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 inferInstance
    let _ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    (equivPointedSpheres _ n (fiberPt he)).symm ∘ mapπ₀ r ∘
      strictFiberBoundaryComponents p q n (SSet.const e) ∘ mapπ₀ f ∘
      equivPointedSpheres B (n+1) b = boundaryMap he := by
  intro q _ _
  funext a
  obtain ⟨S,V,hs,hv,U,T,ha,hd,hu,ht,hU,hc⟩ := realizesBoundary he a
  have hU' : U ≫ (strictHemisphereSourceOver p q n).hom = SSet.const e := by
    change U ≫ liftedSphereLastEvaluation p q n ≫ (pointCotensorNatIso.app E).hom = _
    rw [← Category.assoc,hU,nameEval]
  have hw : (T ≫ targetComparisonOver p q n) ≫ (strictHemisphereTargetOver p q n).hom =
      SSet.const e := by
    rw [← hc, Category.assoc]
    exact (congrArg (U ≫ ·) (Over.w (strictBoundaryRestriction p q n))).trans hU'
  have hT : T ≫ (strictEquatorOver p n).hom = SSet.const e :=
    (congrArg (T ≫ ·) (Over.w (strictTargetComparison p q n)).symm).trans
      ((Category.assoc _ _ _).symm.trans hw)
  have hJ := srcClass he f hf hs hU' hu
  have hR := tgtClass he r hr hv hT ht
  rw [ha] at hJ
  rw [hd] at hR
  have hK := strictFiberBoundaryComponents_apply p q n (SSet.const e) (cls (atPt hU'))
  have hEq := (atPt_map (strictBoundaryRestriction p q n) hU' hw hc).trans
    (atPt_map (strictTargetComparison p q n) hT hw rfl).symm
  let _ := weakEquivalence_kanFiberMap_targetComparison p q n (SSet.const e)
  have hres := (bijective_mapComponents_of_weakEquivalence
    (kanFiberMap (strictTargetComparison p q n) (SSet.const e))).1 (hK.trans hEq)
  simp only [Function.comp_apply]
  rw [← hJ]
  exact (congrArg (fun t => (equivPointedSpheres _ n (fiberPt he)).symm (mapπ₀ r t)) hres).trans
    ((congrArg _ hR).trans (Equiv.symm_apply_apply _ _))

theorem kanMultiplication [Fibration p] [KanComplex B] (he : p.app _ e = b)
    (n : ℕ) :
    let q := stdSimplex.isTerminalObj₀.from B
    let _ : Fibration q := (isFibrant_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 inferInstance
    let _ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    ∃ (f : (pointedSpheres B (n+2) b : SSet.{u}) ⟶ pullback (srcStrict p (n+1)).hom (SSet.const e : Vtx E))
    (_hf : f ≫ strictCoord p (n+1) e = (pointedSpheres B (n+2) b).ι)
    (r : kanFiber (strictEquatorOver p (n+1)) (SSet.const e) ⟶
        (pointedSpheres (fiber p b : SSet.{u}) (n+1) (fiberPt he) : SSet.{u}))
    (_hr : r ≫ (pointedSpheres _ (n+1) (fiberPt he)).ι ≫ (ihom (Equator (n+1))).map (fiber p b).ι =
        pullback.fst (strictEquatorOver p (n+1)).hom (SSet.const e : Vtx E) ≫ pullback.fst _ _),
    let D := (equivPointedSpheres _ (n+1) (fiberPt he)).symm ∘ mapπ₀ r ∘
      strictFiberBoundaryComponents p q (n+1) (SSet.const e) ∘ mapπ₀ f ∘
      equivPointedSpheres B (n+2) b
    D = boundaryMap he ∧ ∀ a a', D (a * a') = D a * D a' := by
  intro q _ _
  obtain ⟨f,hf⟩ := encodeStrict he (n+1)
  obtain ⟨r,hr⟩ := decodeStrict he (n+1)
  refine ⟨f,hf,r,hr,?_⟩
  intro D
  have h : D = boundaryMap he := kanComposite he f hf r hr
  exact ⟨h, by rw [h]; exact boundaryMap_mul he⟩

theorem strictExtAll {A : SSet.{u}} {v w : A ⟶ (pullback (srcStrict p n).hom (SSet.const e : Vtx E))}
    (h : v ≫ strictCoord p n e = w ≫ strictCoord p n e) : v = w := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa only [Category.assoc,strictCoord] using h
      · apply uncurry_injective
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc,Category.assoc]
      change v ≫ pullback.fst _ _ ≫ (srcStrict p n).hom = w ≫ pullback.fst _ _ ≫ (srcStrict p n).hom
      rw [pullback.condition]
      rw [← Category.assoc,← Category.assoc]
      exact congrArg (· ≫ SSet.const e) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem strictSourceIso (he : p.app _ e = b)
    (f : (pointedSpheres B (n+1) b : SSet.{u}) ⟶ pullback (srcStrict p n).hom (SSet.const e : Vtx E))
    (hf : f ≫ strictCoord p n e = (pointedSpheres B (n+1) b).ι) :
    IsIso f := by
  have h : strictCoord p n e ≫ evalAtVertex (boundaryLastVertex (n+1)) B = SSet.const b := by
    rw [strictCoord, ← pre_const_comp_pointCotensor,Category.assoc,Category.assoc]
    let q := stdSimplex.isTerminalObj₀.from B
    change pullback.fst (srcStrict p n).hom (SSet.const e : Vtx E) ≫
      pullback.fst (normalizedSphereEvaluation q n) p ≫ normalizedSphereEvaluation q n = _
    rw [pullback.condition]
    change pullback.fst (srcStrict p n).hom (SSet.const e : Vtx E) ≫ (srcStrict p n).hom ≫ p = _
    rw [← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp, he, SSet.comp_const]
  let j := liftFiber _ _ (strictCoord p n e) h
  have hj : j ≫ (pointedSpheres B (n+1) b).ι = strictCoord p n e := liftFiber_ι _ _
  refine ⟨j, ?_, ?_⟩
  · rw [← cancel_mono (pointedSpheres B (n+1) b).ι, Category.assoc,hj,hf,Category.id_comp]
  · apply strictExtAll
    rw [Category.assoc,hf,hj,Category.id_comp]

abbrev tgtCoord (p : E ⟶ B) (n : ℕ) (e : E _⦋0⦌) :
    kanFiber (strictEquatorOver p n) (SSet.const e) ⟶ (ihom (Equator n)).obj E :=
  pullback.fst (strictEquatorOver p n).hom (SSet.const e : Vtx E) ≫ pullback.fst _ _

theorem targetExt {A : SSet.{u}} {v w : A ⟶ kanFiber (strictEquatorOver p n) (SSet.const e)}
    (h : v ≫ tgtCoord p n e = w ≫ tgtCoord p n e) : v = w := by
  let a := pullback.fst (strictEquatorOver p n).hom (SSet.const e : Vtx E)
  let l := pullback.snd (strictEquatorOver p n).hom (SSet.const e : Vtx E)
  have ha : a ≫ relativeEvaluation p (SSet.const (boundaryLastVertex n)) = l ≫ named e := by
    rw [← cancel_mono (pointCotensorNatIso.app E).hom, Category.assoc, Category.assoc l, named, nameEval]
    exact pullback.condition
  have hs := relBase a l ha (show p.app _ e = p.app _ e from rfl)
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [Category.assoc,tgtCoord] using h
    · change (v ≫ a) ≫ _ = (w ≫ a) ≫ _
      rw [Category.assoc,Category.assoc,hs,← Category.assoc,← Category.assoc]
      exact congrArg (· ≫ named (p.app _ e)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem fiberConst {A K : SSet.{u}} (v : A ⟶ (ihom K).obj (fiber p b : SSet.{u})) :
    (v ≫ (ihom K).map (fiber p b).ι) ≫ (ihom K).map p =
      (stdSimplex.isTerminalObj₀.from A ≫ named b) ≫ constantFamily K B := by
  let t := stdSimplex.isTerminalObj₀.from (fiber p b : SSet.{u})
  have h : (fiber p b).ι ≫ p = t ≫ (SSet.const b : Vtx B) := by
    rw [fiber_ι_comp,SSet.comp_const]
  have ht : v ≫ (ihom K).map t =
      stdSimplex.isTerminalObj₀.from A ≫ nameMap (stdSimplex.isTerminalObj₀.from K) := by
    apply uncurry_injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [Category.assoc,← Functor.map_comp,h,Functor.map_comp,← Category.assoc,ht,
    Category.assoc,Category.assoc,namePost,named,constantFamily,namePre]

theorem strictTargetIso (he : p.app _ e = b)
    (r : kanFiber (strictEquatorOver p n) (SSet.const e) ⟶
        (pointedSpheres (fiber p b : SSet.{u}) n (fiberPt he) : SSet.{u}))
    (hr : r ≫ (pointedSpheres _ n (fiberPt he)).ι ≫ (ihom (Equator n)).map (fiber p b).ι =
        tgtCoord p n e) : IsIso r := by
  let V := (pointedSpheres _ n (fiberPt he)).ι
  let M := (ihom (Equator n)).map (fiber p b).ι
  let l := stdSimplex.isTerminalObj₀.from (pointedSpheres _ n (fiberPt he) : SSet.{u})
  let L : (pointedSpheres _ n (fiberPt he) : SSet.{u}) ⟶ relativeCotensor p (Equator n) :=
    pullback.lift (V ≫ M) (l ≫ named b) (fiberConst V)
  have hL : L ≫ pullback.fst _ _ = V ≫ M := pullback.lift_fst _ _ _
  have h : L ≫ (strictEquatorOver p n).hom = l ≫ (SSet.const e : Vtx E) := by
    change L ≫ (pullback.fst _ _ ≫ pointEvaluation (SSet.const (boundaryLastVertex n)) E) ≫
      (pointCotensorNatIso.app E).hom = _
    rw [Category.assoc (pullback.fst _ _),← Category.assoc L,hL,pointEvaluation,
      pre_const_comp_pointCotensor, Category.assoc, SSet.comp_const]
    refine (congrArg (V ≫ ·) (ihom_map_comp_evalAtVertex (boundaryLastVertex n) (fiber p b).ι)).trans ?_
    rw [← Category.assoc, show V ≫ evalAtVertex (boundaryLastVertex n) _ = SSet.const (fiberPt he) from fiber_ι_comp, SSet.const_comp]
    rfl
  let j := pullback.lift L l h
  have hj : j ≫ tgtCoord p n e = V ≫ M := by
    rw [tgtCoord,← Category.assoc,show j ≫ pullback.fst _ _ = L from pullback.lift_fst _ _ _, hL]
  refine ⟨j, ?_, ?_⟩
  · apply targetExt
    rw [Category.assoc,hj,Category.id_comp]
    exact hr
  · rw [← cancel_mono (V ≫ M),Category.assoc,hr,hj,Category.id_comp]

def componentsIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] : π₀ X ≃ π₀ Y :=
  Equiv.ofBijective (mapπ₀ f) ((isIso_iff_bijective (π₀Functor.map f)).1 inferInstance)

theorem strictCoordinates [Fibration p] [KanComplex B] (he : p.app _ e = b) (m : ℕ) :
    let q := stdSimplex.isTerminalObj₀.from B
    let _ : Fibration q := (isFibrant_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 inferInstance
    let _ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    ∃ (f : (pointedSpheres B (m+2) b : SSet.{u}) ≅ kanFiber
        (strictPulledBackEquatorOver p q (m+2)) (SSet.const e))
      (r : kanFiber (strictEquatorOver p (m+1)) (SSet.const e) ≅
        (pointedSpheres (fiber p b : SSet.{u}) (m+1) (fiberPt he) : SSet.{u})),
      f.hom ≫ strictCoord p (m+1) e = (pointedSpheres B (m+2) b).ι ∧
      r.hom ≫ (pointedSpheres _ (m+1) (fiberPt he)).ι ≫ (ihom (Equator (m+1))).map (fiber p b).ι =
        tgtCoord p (m+1) e ∧
      let I := (equivPointedSpheres B (m+2) b).trans (componentsIso f.hom)
      let O := (componentsIso r.hom).trans (equivPointedSpheres _ (m+1) (fiberPt he)).symm
      let D := strictFiberBoundaryComponents p q (m+1) (SSet.const e)
      (∀ z, O (D z) = boundaryMap he (I.symm z)) ∧
      ∀ z w, O (D (I (I.symm z * I.symm w))) = O (D z) * O (D w) := by
  intro q _ _
  obtain ⟨f,hf⟩ := encodeStrict he (m+1)
  obtain ⟨r,hr⟩ := decodeStrict he (m+1)
  let _ := strictSourceIso he f hf
  let _ := strictTargetIso he r hr
  refine ⟨asIso f,asIso r,hf,hr,?_⟩
  intro I O D
  have h : ∀ z, O (D z) = boundaryMap he (I.symm z) := by
    intro z
    have hh : O (D (I (I.symm z))) = boundaryMap he (I.symm z) :=
      congrFun (kanComposite he f hf r hr) (I.symm z)
    rwa [Equiv.apply_symm_apply] at hh
  refine ⟨h, fun z w => ?_⟩
  rw [h,Equiv.symm_apply_apply,boundaryMap_mul,h z,h w]

theorem allVertices [Fibration p] [KanComplex B] (a : Vtx E) (m : ℕ) :
    let q := stdSimplex.isTerminalObj₀.from B
    let _ : Fibration q := (isFibrant_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 inferInstance
    let _ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    ∃ (e : E _⦋0⦌) (b : B _⦋0⦌) (he : p.app _ e = b)
      (I : SimplicialHomotopyGroup B (m+2) b ≃ π₀ (kanFiber (strictPulledBackEquatorOver p q (m+2)) a))
      (O : π₀ (kanFiber (strictEquatorOver p (m+1)) a) ≃
        SimplicialHomotopyGroup (fiber p b : SSet.{u}) (m+1) (fiberPt he)),
      SSet.const e = a ∧
      ∀ z, O (strictFiberBoundaryComponents p q (m+1) a z) = boundaryMap he (I.symm z) := by
  intro q _ _
  obtain ⟨e, rfl⟩ : ∃ e, a = SSet.const e :=
    ⟨SSet.yonedaEquiv a, by rw [← SSet.yonedaEquiv_symm_zero,Equiv.symm_apply_apply]⟩
  have he : p.app _ e = p.app _ e := rfl
  obtain ⟨f,r,_,_,h,_⟩ := strictCoordinates he m
  exact ⟨e,_,he,(equivPointedSpheres B (m+2) _).trans (componentsIso f.hom),
    (componentsIso r.hom).trans (equivPointedSpheres _ (m+1) (fiberPt he)).symm,rfl,h⟩

end
end HigherToposTheory.SimplicialHomotopyGroup

namespace HigherToposTheory.RelativeHomotopySequence
open SimplicialHomotopyGroup
noncomputable section
attribute [local instance] kanComplex_liftedY fibration_liftedSpacesHom_inst

theorem spacesDelta {X Y : KanCat.{u}} (p : X ⟶ Y) [Fibration p.hom]
    (E : ArrowFiberEquivalence (spacesEdgeOfHom p)) (S : RelativeHomotopySeq (spacesEdgeOfHom p))
    (m : ℕ) (b : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (spaces.ofKan X)) :
    let P := liftedSpacesHom p
    ∃ (x : (liftedY X) _⦋0⦌) (y : (liftedY Y) _⦋0⦌) (he : P.app _ x = y)
      (I : SimplicialHomotopyGroup (liftedY Y) (m+2) y ≃ π₀ (pointSliceFiber (S.pullObj (m+2)).obj b))
      (O : π₀ (pointSliceFiber (S.relObj (m+1)).obj b) ≃
        SimplicialHomotopyGroup (SimplicialHomotopyGroup.fiber P y : SSet.{u+1}) (m+1) (fiberPt he)),
      SSet.const x = b ≫ baseSectionsToLiftedXMap p E ∧
      let D := fiberπ₀Map (S.δMap (m+1)).edge b
      (∀ z, O (D z) = boundaryMap he (I.symm z)) ∧
      ∀ z w, O (D (I (I.symm z * I.symm w))) = O (D z) * O (D w) := by
  intro P
  obtain ⟨x,y,he,I₀,O₀,hx,hD⟩ := allVertices (p := liftedSpacesHom p)
    (b ≫ baseSectionsToLiftedXMap p E) m
  let I := I₀.trans (pullStrictEquiv p E S (m+2) b).symm
  let O := (relStrictEquiv p E S (m+1) b).trans O₀
  refine ⟨x,y,he,I,O,hx,?_⟩
  intro D
  have h : ∀ z, O (D z) = boundaryMap he (I.symm z) := by
    intro z
    exact (congrArg O₀ (relStrictEquiv_δMap p E S (m+1) b z)).trans (hD _)
  refine ⟨h, fun z w => ?_⟩
  rw [h,Equiv.symm_apply_apply,boundaryMap_mul,h z,h w]

end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.SimplicialHomotopyGroup
noncomputable section
variable {E B : SSet.{u}} {p : E ⟶ B} {e : E _⦋0⦌} {b : B _⦋0⦌} {n : ℕ}
open RelativeHomotopySequence MonoidalClosed
theorem componentsInv {X Y : SSet.{u}} (i : X ≅ Y) (v : π₀ Y) :
    (componentsIso i.hom).symm v = mapπ₀ i.inv v := by
  apply (componentsIso i.hom).injective
  rw [Equiv.apply_symm_apply]
  change v = mapπ₀ i.hom (mapπ₀ i.inv v)
  rw [← SSet.mapπ₀_comp_apply, Iso.inv_hom_id]
  exact (ConcreteCategory.congr_hom (π₀Functor.map_id Y) v).symm

theorem coordinatesAt [Fibration p] [KanComplex B] (a : Vtx E) (m : ℕ) :
    let q := stdSimplex.isTerminalObj₀.from B
    let _ : Fibration q := (isFibrant_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 inferInstance
    let _ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    ∃ (e : E _⦋0⦌) (b : B _⦋0⦌) (he : p.app _ e = b)
      (f : (pointedSpheres B (m+2) b : SSet.{u}) ≅ kanFiber
        (strictPulledBackEquatorOver p q (m+2)) a)
      (r : kanFiber (strictEquatorOver p (m+1)) a ≅
        (pointedSpheres (fiber p b : SSet.{u}) (m+1) (fiberPt he) : SSet.{u})),
      a = SSet.const e ∧
      f.hom ≫ pullback.fst (srcStrict p (m+1)).hom a ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
        (pointedSpheres B (m+2) b).ι ∧
      r.hom ≫ (pointedSpheres _ (m+1) (fiberPt he)).ι ≫ (ihom (Equator (m+1))).map (fiber p b).ι =
        pullback.fst (strictEquatorOver p (m+1)).hom a ≫ pullback.fst _ _ ∧
      ∀ z, (equivPointedSpheres _ (m+1) (fiberPt he)).symm
        (mapπ₀ r.hom (strictFiberBoundaryComponents p q (m+1) a z)) =
        boundaryMap he ((equivPointedSpheres B (m+2) b).symm (mapπ₀ f.inv z)) := by
  intro q _ _
  obtain ⟨e, rfl⟩ : ∃ e, a = SSet.const e :=
    ⟨SSet.yonedaEquiv a, by rw [← SSet.yonedaEquiv_symm_zero,Equiv.symm_apply_apply]⟩
  have he : p.app _ e = p.app _ e := rfl
  obtain ⟨f,r,hf,hr,h,_⟩ := strictCoordinates he m
  refine ⟨e,_,he,f,r,rfl,hf,hr,fun z => ?_⟩
  rw [← componentsInv]
  exact h z

end
end HigherToposTheory.SimplicialHomotopyGroup
end
