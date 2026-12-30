module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaChosenFamily
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PrintedCommaCone
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import LeanFormalizations.Quasicategories.InnerAnodyneVertices

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LeftKanExtension HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.presheaves

noncomputable section

variable {A B : SSet.{u}} {f : A ⟶ B} (F : PointwiseFamily f)

private abbrev A₀ := (SSet.uliftFunctor.{u + 1, u}).obj A.op
private abbrev B₁ := (SSet.uliftFunctor.{u + 1, u}).obj B.op
private abbrev s := LeftExtensionCylinder.sourceIn (oppositeLift f) ≫ F.fromCylinder
private abbrev t := LeftExtensionCylinder.targetIn (oppositeLift f) ≫ F.fromCylinder
private abbrev Q := F.shape
private abbrev V := (Δ[0] : SSet.{u + 1})
private abbrev targetAt (d : B₁ (B := B) _⦋0⦌) : (Q F) _⦋0⦌ := (t F).app (op ⦋0⦌) d

private abbrev sourceZero : A₀ (A := A) ⟶ zeroFiber F.time :=
  sourceComparison F.fromCylinder F.over ≫ (zeroFiberIsoFullSubcategory F.time).inv

private theorem sourceZero_inclusion :
    sourceZero F ≫ zeroFiberInclusion F.time = s F := by
  rw [sourceZero, Category.assoc, zeroFiberIsoFullSubcategory_inv_inclusion, sourceComparison_ι]

private theorem sourceZero_equivalence :
    categoricalEquivalences (sourceZero F) :=
  categoricalEquivalences.comp_mem _ _
    (innerAnodyne_sourceComparison F.fromCylinder F.over F.innerAnodyne).categoricalEquivalence
    (categoricalEquivalences.of_isIso _)

private instance chosenShapeQuasicategory : (Q F).Quasicategory := F.quasicategory

private instance chosenZeroQuasicategory : (zeroFiber F.time).Quasicategory := by
  let : (Δ[0] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 0
  let : InnerFibration F.time :=
    (innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{u + 1} 1) F.time).2 inferInstance
  exact quasicategory_of_innerFibration (pullback.snd F.time zeroEndpoint)

private instance originalOppositeQuasicategory {A : SSet.{u}} [A.Quasicategory] :
    (A₀ (A := A)).Quasicategory :=
  (quasicategory_ulift_iff A.op).2 quasicategory_op

set_option backward.isDefEq.respectTransparency false in
/-- The actual time-one zero-fiber link can be tested on the original time-zero
shape, with the cone map still given by the chosen factorization. -/
theorem chosenTimeOne_source_link [A.Quasicategory] (d : B₁ (B := B) _⦋0⦌) :
    ∃ k : relativeLink (s F) (SSet.const (targetAt F d)) ⟶
        relativeLink (zeroFiberInclusion F.time) (SSet.const (targetAt F d)),
      IsCofinal k ∧
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 V) ≫
        linkEvaluation (zeroFiberInclusion F.time) (SSet.const (targetAt F d)) =
          linkEvaluation (s F) (SSet.const (targetAt F d)) := by
  have h : s F ≫ 𝟙 (Q F) = sourceZero F ≫ zeroFiberInclusion F.time := by
    rw [Category.comp_id, sourceZero_inclusion]
  let u : V ⟶ Q F := SSet.const (targetAt F d)
  let k := linkPostcomp h (Category.comp_id u)
  let : (relativeLink (zeroFiberInclusion F.time) u).Quasicategory := quasicategory_relativeLink _ _
  refine ⟨k, isCofinal_of_categoricalEquivalence _ ?_, ?_⟩
  · exact categoricalEquivalences_linkPostcomp h (Category.comp_id u)
      (sourceZero_equivalence F) (categoricalEquivalences.id_mem _)
  · rw [linkPostcomp_evaluation, Category.comp_id]

private abbrev intervalModel (δ : A₀ (A := A) ⟶ B₁ (B := B)) :=
  cocartesianIntervalCorrespondence δ

private abbrev chosenModel (f : A ⟶ B) := (intervalModel (oppositeLift f)).total

private abbrev timeOneCylinderComparison (f : A ⟶ B) :
    LeftExtensionCylinder (oppositeLift f) ⟶ chosenModel f :=
  pushout.desc (cocartesianIntervalCylinder (oppositeLift f)).hom
    (intervalModel (oppositeLift f)).targetInclusion
    (cocartesianIntervalCylinder (oppositeLift f)).atTarget

set_option backward.isDefEq.respectTransparency false in
private theorem exists_chosenTimeOne_model [A.Quasicategory] [B.Quasicategory] :
    ∃ g : Q F ⟶ chosenModel f,
      g ≫ (intervalModel (oppositeLift f)).projection = F.time ∧
      F.fromCylinder ≫ g = timeOneCylinderComparison f ∧
      categoricalEquivalences g := by
  let δ := oppositeLift f
  let p := (intervalModel δ).projection
  let : InnerFibration p := ⟨((isCocartesianFibration_iff_shared _).1 (isCocartesianFibration_cocartesianIntervalCorrespondence δ)).1⟩
  let sq : CommSq (timeOneCylinderComparison f) F.fromCylinder p F.time :=
    ⟨(cylinderComparison_over δ).trans F.over.symm⟩
  obtain ⟨l⟩ := ((F.innerAnodyne _ (mem_innerFibrations _)).sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_right, l.fac_left,
    categoricalEquivalences.of_precomp _ _ F.innerAnodyne.categoricalEquivalence
      (l.fac_left.symm ▸ categoricalEquivalences_cylinderComparison δ)⟩


private abbrev Pt := (Δ[0] : SSet.{v})

private abbrev vertexLink {C D : SSet.{v}} (i : C ⟶ D) (y : D _⦋0⦌) :=
  relativeLink i (SSet.const (X := Pt) y)

private abbrev vertexLinkPostcomp {C D E : SSet.{v}} (i : C ⟶ D) (r : D ⟶ E) (y : D _⦋0⦌) :
    vertexLink i y ⟶ vertexLink (i ≫ r) (r.app (op ⦋0⦌) y) :=
  linkPostcomp (Category.id_comp (i ≫ r)).symm (SSet.const_comp (X := Pt) y r)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
private theorem vertexLink_probe {C D T : SSet.{v}} (i : C ⟶ D) (x : C _⦋0⦌) (y : D _⦋0⦌)
    (k : T ⟶ pullback (linkProjection i (SSet.const (X := Pt) y)) (SSet.const (X := Pt) x)) :
    let b := SSet.const (X := Pt) y
    let v := SSet.const (X := Pt) x
    let p := linkProjection i b
    let e := sharedLinkFiberIso i b v (SSet.const_comp x i)
    let m : T ⟶ LeanFormalizations.Quasicategories.rightMappingSpace (i.app (op ⦋0⦌) x) y := k ≫ e.hom
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T (i.app (op ⦋0⦌) x) y m).val =
      simplicialJoinBifunctor.map ((k ≫ pullback.fst p v) ×ₘ 𝟙 Pt) ≫ linkEvaluation i b := by
  intro b v p e m
  let j := k ≫ pullback.fst p v
  let H := (simplicialJoinUnderRightAdjunction Pt).homEquiv T (Under.mk b)
  let π := pullback.fst (leftJoinExtensionsProjection b) (SSet.const (X := Pt) (i.app (op ⦋0⦌) x))
  rw [linkEvaluation_on_probe]
  change (H.symm (m ≫ π)).right = (simplicialOvercategoryHomEquiv b T _).val
  have hh : e.hom ≫ π =
      pullback.fst p v ≫ pullback.fst (simplicialOvercategoryProjection b) i ≫ (simplicialOvercategoryIsoShared b).hom :=
    sharedLinkFiberIso_fst i b v (SSet.const_comp x i)
  change (H.symm ((k ≫ e.hom) ≫ π)).right = _
  rw [Category.assoc, hh]
  change (H.symm (k ≫ pullback.fst p v ≫ pullback.fst (simplicialOvercategoryProjection b) i ≫
    (simplicialOvercategoryIsoShared b).hom)).right =
      (simplicialOvercategoryHomEquiv b T (k ≫ pullback.fst p v ≫
        pullback.fst (simplicialOvercategoryProjection b) i)).val
  have h := (simplicialOvercategoryIsoShared_homEquiv b (j ≫ pullback.fst (simplicialOvercategoryProjection b) i)).symm
  dsimp only [j] at h
  simp only [Category.assoc] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
private theorem vertexLink_fiberPostcomp {C D E : SSet.{v}} (i : C ⟶ D) (r : D ⟶ E)
    (x : C _⦋0⦌) (y : D _⦋0⦌) :
    let j := vertexLinkPostcomp i r y
    let z := SSet.const (X := Pt) x
    let p := linkProjection i (SSet.const (X := Pt) y)
    let q := linkProjection (i ≫ r) (SSet.const (X := Pt) (r.app (op ⦋0⦌) y))
    let o : Over.mk p ⟶ Over.mk q := Over.homMk j (by
      change vertexLinkPostcomp i r y ≫ q = p
      rw [vertexLinkPostcomp, linkPostcomp_projection, Category.comp_id])
    ((Over.pullback z).map o).left ≫
        (sharedLinkFiberIso (i ≫ r) (SSet.const (X := Pt) (r.app (op ⦋0⦌) y)) z
          (SSet.const_comp x (i ≫ r))).hom =
      (sharedLinkFiberIso i (SSet.const (X := Pt) y) z (SSet.const_comp x i)).hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap r (i.app (op ⦋0⦌) x) y := by
  intro j z p q o
  let W := pullback p z
  let a := ((Over.pullback z).map o).left
  let e := sharedLinkFiberIso i (SSet.const (X := Pt) y) z (SSet.const_comp x i)
  let e' := sharedLinkFiberIso (i ≫ r) (SSet.const (X := Pt) (r.app (op ⦋0⦌) y)) z
    (SSet.const_comp x (i ≫ r))
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv W
    ((i ≫ r).app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)).injective
  apply Subtype.ext
  change (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv W _ _ (a ≫ e'.hom)).val =
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv W _ _ (e.hom ≫ _)).val
  rw [vertexLink_probe]
  have hmap := LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv r
    (i.app (op ⦋0⦌) x) y e.hom
  rw [show (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv W
      ((i ≫ r).app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y) (e.hom ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap r (i.app (op ⦋0⦌) x) y)).val = _ from hmap]
  have hk : a ≫ pullback.fst q z = pullback.fst p z ≫ j := pullback.lift_fst _ _ _
  rw [hk]
  have h : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv W _ _ e.hom).val =
      simplicialJoinBifunctor.map (pullback.fst p z ×ₘ 𝟙 Pt) ≫ linkEvaluation i (SSet.const (X := Pt) y) := by
    simpa only [Category.id_comp] using vertexLink_probe i x y (𝟙 W)
  rw [h]
  have hs : ((pullback.fst p z ≫ j) ×ₘ 𝟙 Pt) =
      (pullback.fst p z ×ₘ 𝟙 Pt) ≫ (j ×ₘ 𝟙 Pt) := by rw [prod_comp, Category.id_comp]
  rw [hs, CategoryTheory.Functor.map_comp, Category.assoc]
  change _ ≫ simplicialJoinBifunctor.map ((vertexLinkPostcomp i r y) ×ₘ 𝟙 Pt) ≫ _ = _
  rw [vertexLinkPostcomp, linkPostcomp_evaluation, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem isCofinal_vertexLinkPostcomp {C D E : SSet.{v}} [D.Quasicategory] [E.Quasicategory]
    (i : C ⟶ D) (r : D ⟶ E) (y : D _⦋0⦌)
    (hr : ∀ x : C _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap r (i.app (op ⦋0⦌) x) y))) :
    IsCofinal (vertexLinkPostcomp i r y) := by
  let k := vertexLinkPostcomp i r y
  let p := linkProjection i (SSet.const (X := Pt) y)
  let q := linkProjection (i ≫ r) (SSet.const (X := Pt) (r.app (op ⦋0⦌) y))
  let o : Over.mk p ⟶ Over.mk q :=
    Over.homMk k (by
      change vertexLinkPostcomp i r y ≫ q = p
      rw [vertexLinkPostcomp, linkPostcomp_projection, Category.comp_id])
  have hp : rightFibrations (Over.mk p).hom := rightFibrations_linkProjection _ _
  have hq : rightFibrations (Over.mk q).hom := rightFibrations_linkProjection _ _
  have h (v : Pt ⟶ C) : IsIso (toKanHomotopyCategory.map ((Over.pullback v).map o).left) := by
    let x := SSet.yonedaEquiv v
    have hv : SSet.const (X := Pt) x = v := const_eq v
    rw [← hv]
    have he := congrArg (toKanHomotopyCategory.map) (vertexLink_fiberPostcomp i r x y)
    simp only [Functor.map_comp] at he
    have hIso : IsIso (toKanHomotopyCategory.map ((Over.pullback (SSet.const (X := Pt) x)).map o).left ≫
        toKanHomotopyCategory.map (sharedLinkFiberIso (i ≫ r) (SSet.const (X := Pt) (r.app (op ⦋0⦌) y))
          (SSet.const (X := Pt) x) (SSet.const_comp x (i ≫ r))).hom) := by
      rw [he]
      let _ := hr x
      infer_instance
    exact IsIso.of_isIso_comp_right (toKanHomotopyCategory.map ((Over.pullback (SSet.const (X := Pt) x)).map o).left)
      (toKanHomotopyCategory.map (sharedLinkFiberIso (i ≫ r) (SSet.const (X := Pt) (r.app (op ⦋0⦌) y))
        (SSet.const (X := Pt) x) (SSet.const_comp x (i ≫ r))).hom)
  obtain ⟨Z, a, b, hab, _, ha, hb⟩ := factors_rightFibration_comparison o hp hq h
  have hfac : a.left ≫ b.left = k := congrArg Over.Hom.left hab
  have hc : IsCofinal a.left :=
    isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2 ha)
  have hbt : trivialKanFibrations b.left := by
    change SSet.modelCategoryQuillen.I.rlp _
    rwa [← SSet.rlp_monomorphisms]
  have hd : IsCofinal b.left := isCofinal_of_trivialKanFibrations hbt
  change IsCofinal k
  rw [← hfac]
  exact hc.comp hd


set_option backward.isDefEq.respectTransparency false in
private theorem isCofinal_named_vertexLinkPostcomp {C D E : SSet.{v}} [D.Quasicategory] [E.Quasicategory]
    (i : C ⟶ D) (r : D ⟶ E) (y : D _⦋0⦌) (i' : C ⟶ E) (y' : E _⦋0⦌)
    (hi : i ≫ r = i') (hy : r.app (op ⦋0⦌) y = y')
    (hr : ∀ x : C _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap r (i.app (op ⦋0⦌) x) y))) :
    IsCofinal (linkPostcomp (hi.trans (Category.id_comp _).symm)
      ((SSet.const_comp (X := Pt) y r).trans (congrArg SSet.const hy))) := by
  subst i'
  subst y'
  exact isCofinal_vertexLinkPostcomp i r y hr


private abbrev originalCommaLinkIso {A B : SSet.{u}} (f : A ⟶ B) (d : B _⦋0⦌) :
    vertexLink (oppositeLift f) (printedYonedaEvaluationVertex d) ≅ originalComma f d :=
  pullbackSymmetry (targetOver d) (oppositeLift f)

private abbrev originalCommaEvaluation {A B : SSet.{u}} (f : A ⟶ B) (d : B _⦋0⦌) :=
  (simplicialOvercategoryHomEquiv (SSet.const (X := V) (printedYonedaEvaluationVertex d)) (originalComma f d)
    (pullback.snd (oppositeLift f) (targetOver d))).val

set_option backward.isDefEq.respectTransparency false in
private theorem originalCommaLinkIso_evaluation {A B : SSet.{u}} (f : A ⟶ B) (d : B _⦋0⦌) :
    simplicialJoinBifunctor.map ((originalCommaLinkIso f d).hom ×ₘ 𝟙 V) ≫ originalCommaEvaluation f d =
      linkEvaluation (oppositeLift f) (SSet.const (X := V) (printedYonedaEvaluationVertex d)) := by
  unfold originalCommaEvaluation
  rw [← simplicialOvercategoryHomEquiv_naturality, pullbackSymmetry_hom_comp_snd]
  have h := linkEvaluation_on_probe (oppositeLift f) (SSet.const (X := V) (printedYonedaEvaluationVertex d))
    (𝟙 (vertexLink (oppositeLift f) (printedYonedaEvaluationVertex d)))
  rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at h
  exact h.symm


set_option backward.isDefEq.respectTransparency false in
/-- The time-one link of the given factorization and the literal comma over
the original target admit a common comparison over the original source.
The left leg keeps the chosen link evaluation. The right leg acts by the
original target coordinate and fixes the target apex. -/
theorem chosenTimeOne_commaComparison [A.Quasicategory] [B.Quasicategory] (d : B _⦋0⦌) :
    let y := printedYonedaEvaluationVertex d
    let u := SSet.const (X := V) (targetAt F y)
    ∃ (r : Q F ⟶ B₁ (B := B))
      (l : relativeLink (s F) u ⟶ relativeLink (zeroFiberInclusion F.time) u)
      (k : relativeLink (s F) u ⟶ originalComma f d),
      IsCofinal l ∧ IsCofinal k ∧
      s F ≫ r = oppositeLift f ∧ t F ≫ r = 𝟙 _ ∧
      k ≫ commaProjection f d = linkProjection (s F) u ∧
      simplicialJoinBifunctor.map (l ×ₘ 𝟙 V) ≫ linkEvaluation (zeroFiberInclusion F.time) u =
        linkEvaluation (s F) u ∧
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 V) ≫
        originalCommaEvaluation f d = linkEvaluation (s F) u ≫ r := by
  intro y u
  let δ := oppositeLift f
  let M := intervalModel δ
  let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  obtain ⟨g, _, hg, heq⟩ := exists_chosenTimeOne_model F
  have hs : s F ≫ g = M.sourceInclusion := by
    change (LeftExtensionCylinder.sourceIn δ ≫ F.fromCylinder) ≫ g = _
    rw [Category.assoc, hg]
    exact sourceIn_cylinderComparison δ
  have ht : t F ≫ g = M.targetInclusion := by
    change (LeftExtensionCylinder.targetIn δ ≫ F.fromCylinder) ≫ g = _
    rw [Category.assoc, hg]
    exact targetIn_cylinderComparison δ
  let w := M.targetInclusion.app (op ⦋0⦌) y
  let : (vertexLink M.sourceInclusion w).Quasicategory := quasicategory_relativeLink _ _
  have hu : u ≫ g = SSet.const (X := V) w :=
    (SSet.const_comp _ _).trans (congrArg SSet.const ((vertex_congr ht y)))
  let e := linkPostcomp (hs.trans (Category.id_comp _).symm) hu
  have he : categoricalEquivalences e :=
    categoricalEquivalences_linkPostcomp (hs.trans (Category.id_comp _).symm) hu
      (categoricalEquivalences.id_mem _) heq
  let rM := targetCoordinate δ
  have hsr : M.sourceInclusion ≫ rM = δ := sourceInclusion_targetCoordinate δ
  have htr : M.targetInclusion ≫ rM = 𝟙 _ := targetInclusion_targetCoordinate δ
  have hlast : SSet.const (X := V) w ≫ rM = SSet.const y := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (vertex_congr htr y)
  let b := linkPostcomp (hsr.trans (Category.id_comp _).symm) hlast
  have hb : IsCofinal b := isCofinal_named_vertexLinkPostcomp M.sourceInclusion rM w δ y
    hsr (vertex_congr htr y) (fun x ↦ isIso_H_map_rightMappingSpace_targetCoordinate δ x y)
  let c := originalCommaLinkIso f d
  let k := e ≫ b ≫ c.hom
  obtain ⟨l, hl, hle⟩ := chosenTimeOne_source_link F y
  refine ⟨g ≫ rM, l, k, hl, ((isCofinal_of_categoricalEquivalence _ he).comp hb).comp (isCofinal_of_isIso c.hom),
    ?_, ?_, ?_, hle, ?_⟩
  · rw [← Category.assoc, hs, hsr]
  · rw [← Category.assoc, ht, htr]
  · change (e ≫ b ≫ c.hom) ≫ commaProjection f d = _
    have hc : c.hom ≫ commaProjection f d = linkProjection δ (SSet.const (X := V) y) :=
      pullbackSymmetry_hom_comp_fst _ _
    simp only [Category.assoc]
    rw [hc, linkPostcomp_projection, Category.comp_id, linkPostcomp_projection, Category.comp_id]
  · change simplicialJoinBifunctor.map ((e ≫ b ≫ c.hom) ×ₘ 𝟙 V) ≫ _ = _
    have hprod : ((e ≫ b ≫ c.hom) ×ₘ 𝟙 V) =
        (e ×ₘ 𝟙 V) ≫ (b ×ₘ 𝟙 V) ≫ (c.hom ×ₘ 𝟙 V) := by
      rw [prod_comp, prod_comp, Category.comp_id, Category.comp_id]
    rw [hprod, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
      originalCommaLinkIso_evaluation, linkPostcomp_evaluation, linkPostcomp_evaluation_assoc]

end
end HigherToposTheory.presheaves
