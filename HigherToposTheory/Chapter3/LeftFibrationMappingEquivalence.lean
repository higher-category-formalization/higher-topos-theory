module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import HigherToposTheory.Chapter3.MappingRightFibration
import all HigherToposTheory.Chapter3.MappingRightFibration

/-!
# Mapping precomposition along left fibrations with weakly trivial fibers

A morphism over a fixed base induces a contravariant map of mapping right
fibrations. Its action on section spaces and strict vertex fibers commutes
with `mappingRightSectionIso` and `mappingRightFibrationFiberIso` via
precomposition on the pulled-back fiber sources.

Specializing to `q : E ⟶ B` over `𝟙 B`, if `q` is a left fibration and for
every vertex `v : Δ[0] ⟶ B` the constant diagonal
`X ⟶ (ihom (pullback v q)).obj X` into a Kan complex `X` is a geometric weak
equivalence, then the actual precomposition map
`(MonoidalClosed.pre q).app X : (ihom B).obj X ⟶ (ihom E).obj X`
has a simplicial homotopy inverse and is a geometric weak equivalence.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

/-- Change of fiber source in a pullback along a fixed probe `a : A ⟶ S`. -/
def pullbackSourceMap {A E E' S : SSet.{u}} {p : E ⟶ S} {q : E' ⟶ S}
    (f : E' ⟶ E) (hf : f ≫ p = q) (a : A ⟶ S) :
    pullback a q ⟶ pullback a p :=
  pullback.lift (pullback.fst a q) (pullback.snd a q ≫ f)
    (by rw [Category.assoc, hf, pullback.condition])

@[reassoc (attr := simp)]
theorem pullbackSourceMap_fst {A E E' S : SSet.{u}} {p : E ⟶ S} {q : E' ⟶ S}
    (f : E' ⟶ E) (hf : f ≫ p = q) (a : A ⟶ S) :
    pullbackSourceMap f hf a ≫ pullback.fst a p = pullback.fst a q :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pullbackSourceMap_snd {A E E' S : SSet.{u}} {p : E ⟶ S} {q : E' ⟶ S}
    (f : E' ⟶ E) (hf : f ≫ p = q) (a : A ⟶ S) :
    pullbackSourceMap f hf a ≫ pullback.snd a p = pullback.snd a q ≫ f :=
  pullback.lift_snd _ _ _

/-- A morphism `f : E' ⟶ E` over `S` induces a contravariant morphism of
mapping right fibrations over `S` by precomposition on pulled-back fibers. -/
def mappingRightFibrationPre {E E' S : SSet.{u}} {p : E ⟶ S} {q : E' ⟶ S}
    (f : E' ⟶ E) (hf : f ≫ p = q) (Y : SSet.{u}) :
    mappingRightFibration p Y ⟶ mappingRightFibration q Y :=
  (mappingRightAdjunction q).homEquiv (mappingRightFibration p Y) Y
    (pullbackSourceMap f hf (mappingRightFibration p Y).hom ≫
      ((mappingRightAdjunction p).homEquiv (mappingRightFibration p Y) Y).symm (𝟙 _))

private theorem overPullbackMap_comp_pullbackSourceMap {A B E E' S : SSet.{u}}
    {p : E ⟶ S} {q : E' ⟶ S} (f : E' ⟶ E) (hf : f ≫ p = q)
    {a : A ⟶ S} {b : B ⟶ S} (u : Over.mk a ⟶ Over.mk b) :
    ((Over.pullback q).map u).left ≫ pullbackSourceMap f hf b =
      pullbackSourceMap f hf a ≫ ((Over.pullback p).map u).left := by
  apply pullback.hom_ext
  · simp [Over.pullback_map_left]
  · simp [Over.pullback_map_left]

/-- Transposing composition with `mappingRightFibrationPre` under the mapping
right adjunction is precomposition with `pullbackSourceMap`. -/
theorem mappingRightAdjunction_homEquiv_symm_comp_pre {E E' S : SSet.{u}} {A : Over S}
    {p : E ⟶ S} {q : E' ⟶ S} (f : E' ⟶ E) (hf : f ≫ p = q) (Y : SSet.{u})
    (u : A ⟶ mappingRightFibration p Y) :
    ((mappingRightAdjunction q).homEquiv A Y).symm (u ≫ mappingRightFibrationPre f hf Y) =
      pullbackSourceMap f hf A.hom ≫ ((mappingRightAdjunction p).homEquiv A Y).symm u := by
  rw [Adjunction.homEquiv_naturality_left_symm]
  dsimp only [mappingRightFibrationPre]
  rw [Equiv.symm_apply_apply, ← Category.assoc]
  have hsq : ((Over.pullback q).map u).left ≫
      pullbackSourceMap f hf (mappingRightFibration p Y).hom =
      pullbackSourceMap f hf A.hom ≫ ((Over.pullback p).map u).left :=
    overPullbackMap_comp_pullbackSourceMap f hf (a := A.hom)
      (b := (mappingRightFibration p Y).hom) u
  change (((Over.pullback q).map u).left ≫
      pullbackSourceMap f hf (mappingRightFibration p Y).hom) ≫ _ = _
  rw [hsq, Category.assoc]
  congr 1
  exact ((mappingRightAdjunction p).homEquiv_naturality_left_symm u (𝟙 _)).symm.trans
    (by rw [Category.comp_id])

set_option backward.isDefEq.respectTransparency false in
private theorem parameterPullbackIso_inv_comp_pullbackSourceMap {A E E' S T : SSet.{u}}
    {p : E ⟶ S} {q : E' ⟶ S} (f : E' ⟶ E) (hf : f ≫ p = q) (a : A ⟶ S) :
    (parameterPullbackIso a q T).inv ≫ pullbackSourceMap f hf (fst A T ≫ a) =
      (pullbackSourceMap f hf a ▷ T) ≫ (parameterPullbackIso a p T).inv := by
  apply pullback.hom_ext
  · change (parameterPullbackInv a q T ≫ pullbackSourceMap f hf (fst A T ≫ a)) ≫
      pullback.fst (fst A T ≫ a) p = _
    rw [Category.assoc, pullbackSourceMap_fst, parameterPullbackInv_fst]
    change _ = ((pullbackSourceMap f hf a ▷ T) ≫ parameterPullbackInv a p T) ≫
      pullback.fst (fst A T ≫ a) p
    rw [Category.assoc, parameterPullbackInv_fst]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  · change (parameterPullbackInv a q T ≫ pullbackSourceMap f hf (fst A T ≫ a)) ≫
      pullback.snd (fst A T ≫ a) p = _
    rw [Category.assoc, pullbackSourceMap_snd, parameterPullbackInv_snd_assoc]
    change _ = ((pullbackSourceMap f hf a ▷ T) ≫ parameterPullbackInv a p T) ≫
      pullback.snd (fst A T ≫ a) p
    rw [Category.assoc, parameterPullbackInv_snd, whiskerRight_fst_assoc, pullbackSourceMap_snd]

set_option backward.isDefEq.respectTransparency false in
/-- Change-of-fiber-source naturality on parameterized section families. -/
theorem mappingRightSectionHomEquiv_postcompose {A E E' S Y T : SSet.{u}}
    {p : E ⟶ S} {q : E' ⟶ S} (f : E' ⟶ E) (hf : f ≫ p = q) (a : A ⟶ S)
    (g : T ⟶ sectionSpace (mappingRightFibration p Y).hom a) :
    mappingRightSectionHomEquiv q Y a T
        (g ≫ sectionSpacePostcompose (mappingRightFibration p Y).hom (mappingRightFibration q Y).hom
          (mappingRightFibrationPre f hf Y).left (mappingRightFibrationPre f hf Y).w a) =
      (pullbackSourceMap f hf a ▷ T) ≫ mappingRightSectionHomEquiv p Y a T g := by
  let P := mappingRightFibration p Y
  let Q := mappingRightFibration q Y
  let φ := mappingRightFibrationPre f hf Y
  have hprobe : sectionProbeEquiv a Q T
      (g ≫ sectionSpacePostcompose P.hom Q.hom φ.left φ.w a) =
      sectionProbeEquiv a P T g ≫ φ := by
    apply Over.OverMorphism.ext
    exact sectionSpaceHomEquiv_comp_postcompose P.hom Q.hom φ.left φ.w a g
  change (parameterPullbackIso a q T).inv ≫
      ((mappingRightAdjunction q).homEquiv (parameterProbe a T) Y).symm
        (sectionProbeEquiv a Q T (g ≫ sectionSpacePostcompose P.hom Q.hom φ.left φ.w a)) ≫ 𝟙 Y =
    (pullbackSourceMap f hf a ▷ T) ≫ (parameterPullbackIso a p T).inv ≫
      ((mappingRightAdjunction p).homEquiv (parameterProbe a T) Y).symm
        (sectionProbeEquiv a P T g) ≫ 𝟙 Y
  rw [hprobe, mappingRightAdjunction_homEquiv_symm_comp_pre f hf Y,
    Category.comp_id, Category.comp_id, ← Category.assoc]
  change ((parameterPullbackIso a q T).inv ≫ pullbackSourceMap f hf (fst A T ≫ a)) ≫ _ = _
  rw [parameterPullbackIso_inv_comp_pullbackSourceMap, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Change-of-fiber-source naturality of the section-space chart
`mappingRightSectionIso`. -/
@[reassoc]
theorem mappingRightSectionIso_postcompose {A E E' S : SSet.{u}}
    {p : E ⟶ S} {q : E' ⟶ S} (f : E' ⟶ E) (hf : f ≫ p = q) (Y : SSet.{u}) (a : A ⟶ S) :
    sectionSpacePostcompose (mappingRightFibration p Y).hom (mappingRightFibration q Y).hom
        (mappingRightFibrationPre f hf Y).left (mappingRightFibrationPre f hf Y).w a ≫
      (mappingRightSectionIso q Y a).hom =
    (mappingRightSectionIso p Y a).hom ≫ (pre (pullbackSourceMap f hf a)).app Y := by
  let P := mappingRightFibration p Y
  let Q := mappingRightFibration q Y
  let φ := mappingRightFibrationPre f hf Y
  let T := sectionSpace P.hom a
  let U := sectionSpace Q.hom a
  let k := sectionSpacePostcompose P.hom Q.hom φ.left φ.w a
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app]
  change pullback a q ◁ k ≫ uncurry (curry (mappingRightSectionHomEquiv q Y a U (𝟙 U))) =
    pullbackSourceMap f hf a ▷ T ≫ uncurry (curry (mappingRightSectionHomEquiv p Y a T (𝟙 T)))
  rw [uncurry_curry, uncurry_curry, ← mappingRightSectionHomEquiv_parameter, Category.comp_id]
  simpa only [Category.id_comp] using mappingRightSectionHomEquiv_postcompose f hf a (𝟙 T)

private theorem pointSectionSpaceIso_postcompose {S : SSet.{u}} {P Q : Over S}
    (φ : P ⟶ Q) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    sectionSpacePostcompose P.hom Q.hom φ.left φ.w v ≫ (pointSectionSpaceIso Q.hom v).hom =
      (pointSectionSpaceIso P.hom v).hom ≫ vertexFiberMap P.hom Q.hom φ.left φ.w v := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pointSectionSpaceIso_hom_fst, vertexFiberMap, pullback.lift_fst,
      pointSectionSpaceIso_hom_fst_assoc]
    have h := pointCotensorNatIso.hom.naturality φ.left
    change (ihom (Δ[0] : SSet.{u})).map φ.left ≫ pointCotensorNatIso.hom.app Q.left =
      pointCotensorNatIso.hom.app P.left ≫ φ.left at h
    rw [sectionSpacePostcompose, pullback.lift_fst_assoc, Category.assoc, h]
  · simp only [Category.assoc, pointSectionSpaceIso_hom_snd, vertexFiberMap, pullback.lift_snd,
      sectionSpacePostcompose]

/-- Change-of-fiber-source naturality of the strict vertex-fiber chart
`mappingRightFibrationFiberIso`. -/
@[reassoc]
theorem mappingRightFibrationFiberIso_postcompose {E E' S : SSet.{u}}
    {p : E ⟶ S} {q : E' ⟶ S} (f : E' ⟶ E) (hf : f ≫ p = q) (Y : SSet.{u})
    (v : (Δ[0] : SSet.{u}) ⟶ S) :
    vertexFiberMap (mappingRightFibration p Y).hom (mappingRightFibration q Y).hom
        (mappingRightFibrationPre f hf Y).left (mappingRightFibrationPre f hf Y).w v ≫
      (mappingRightFibrationFiberIso q Y v).hom =
    (mappingRightFibrationFiberIso p Y v).hom ≫ (pre (pullbackSourceMap f hf v)).app Y := by
  let P := mappingRightFibration p Y
  let Q := mappingRightFibration q Y
  let φ := mappingRightFibrationPre f hf Y
  have hpt : vertexFiberMap P.hom Q.hom φ.left φ.w v ≫ (pointSectionSpaceIso Q.hom v).inv =
      (pointSectionSpaceIso P.hom v).inv ≫ sectionSpacePostcompose P.hom Q.hom φ.left φ.w v := by
    rw [Iso.comp_inv_eq, Category.assoc, pointSectionSpaceIso_postcompose φ v, Iso.inv_hom_id_assoc]
  change vertexFiberMap P.hom Q.hom φ.left φ.w v ≫
      (pointSectionSpaceIso Q.hom v).inv ≫ (mappingRightSectionIso q Y v).hom =
    ((pointSectionSpaceIso P.hom v).inv ≫ (mappingRightSectionIso p Y v).hom) ≫
      (pre (pullbackSourceMap f hf v)).app Y
  rw [← Category.assoc, hpt, Category.assoc, mappingRightSectionIso_postcompose, Category.assoc]

private def ihomPreIso {A A' : SSet.{u}} (e : A ≅ A') (X : SSet.{u}) :
    (ihom A).obj X ≅ (ihom A').obj X where
  hom := (pre e.inv).app X
  inv := (pre e.hom).app X
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]
    rfl
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]
    rfl

private def pullbackIdLeftIso {A B : SSet.{u}} (a : A ⟶ B) :
    pullback a (𝟙 B) ≅ A where
  hom := pullback.fst a (𝟙 B)
  inv := pullback.lift (𝟙 A) a (by rw [Category.id_comp, Category.comp_id])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · simp [pullback.condition]
  inv_hom_id := by simp

private def pullbackIdRightIso {E B : SSet.{u}} (q : E ⟶ B) :
    pullback (𝟙 B) q ≅ E where
  hom := pullback.snd (𝟙 B) q
  inv := pullback.lift q (𝟙 E) (by rw [Category.comp_id, Category.id_comp])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp [← pullback.condition]
    · simp
  inv_hom_id := by simp

private theorem pointCotensorNatIso_inv_comp_pre {A X : SSet.{u}} (t : A ⟶ Δ[0]) :
    pointCotensorNatIso.inv.app X ≫ (pre t).app X = curry (snd A X) := by
  have hpoint : pointCotensorNatIso.inv.app X = curry (snd (Δ[0] : SSet.{u}) X) := by
    rw [← cancel_mono (pointCotensorNatIso.hom.app X), Iso.inv_hom_id_app]
    change 𝟙 X = curry (snd (Δ[0] : SSet.{u}) X) ≫ pointCotensorNatIso.hom.app X
    rw [pointCotensorNatIso_hom_app, ← Category.assoc]
    have hnat : curry (snd (Δ[0] : SSet.{u}) X) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
          (Δ[0] : SSet.{u}) ◁ curry (snd (Δ[0] : SSet.{u}) X) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [hnat, Category.assoc]
    change 𝟙 X = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      uncurry (curry (snd (Δ[0] : SSet.{u}) X))
    rw [uncurry_curry, lift_snd]
  rw [hpoint]
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_curry, uncurry_curry]
  exact whiskerRight_snd t X

/-- If `q : E ⟶ B` is a left fibration and for every vertex `v : Δ[0] ⟶ B`
the constant diagonal `X ⟶ (ihom (pullback v q)).obj X` into a Kan complex `X`
is a geometric weak equivalence, then precomposition along `q` has a simplicial
homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_pre_of_leftFibrations_of_fiberDiagonal
    {E B X : SSet.{u}} [X.KanComplex] (q : E ⟶ B) (hq : leftFibrations q)
    (hfib : ∀ v : (Δ[0] : SSet.{u}) ⟶ B,
      simplicialGeometricWeakEquivalences (curry (snd (pullback v q) X))) :
    HasSimplicialHomotopyInverse ((pre q).app X) := by
  let P := mappingRightFibration (𝟙 B) X
  let Q := mappingRightFibration q X
  let φ : P ⟶ Q := mappingRightFibrationPre q (Category.comp_id q) X
  have hpR : rightFibrations P.hom :=
    rightFibrations_mappingRightFibration (𝟙 B) (leftFibrations.id_mem B)
  have hqR : rightFibrations Q.hom :=
    rightFibrations_mappingRightFibration q hq
  have hpt : RightFibrationPointwiseEquivalence φ := by
    intro v
    have hΔ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    let : (pullback P.hom v).KanComplex := kanComplex_pullback_of_rightFibrations _ hpR _
    let : (pullback Q.hom v).KanComplex := kanComplex_pullback_of_rightFibrations _ hqR _
    let eDom : pullback P.hom v ≅ X :=
      mappingRightFibrationFiberIso (𝟙 B) X v ≪≫
        ihomPreIso (pullbackIdLeftIso v) X ≪≫
        pointCotensorNatIso.app X
    let eCod : pullback Q.hom v ≅ (ihom (pullback v q)).obj X :=
      mappingRightFibrationFiberIso q X v
    have hsrc : pullback.fst v q ≫ (pullbackIdLeftIso v).inv =
        pullbackSourceMap q (Category.comp_id q) v := by
      apply pullback.hom_ext
      · simp [pullbackIdLeftIso]
      · simp [pullbackIdLeftIso, pullback.condition]
    have hsq : vertexFiberMap P.hom Q.hom φ.left φ.w v ≫ eCod.hom =
        eDom.hom ≫ curry (snd (pullback v q) X) := by
      have hnat := mappingRightFibrationFiberIso_postcompose q (Category.comp_id q) X v
      dsimp only [eDom, eCod, Iso.trans_hom, ihomPreIso]
      rw [Category.assoc, Category.assoc, ← pointCotensorNatIso_inv_comp_pre (pullback.fst v q)]
      change _ = _ ≫ _ ≫ pointCotensorNatIso.hom.app X ≫ pointCotensorNatIso.inv.app X ≫ _
      rw [Iso.hom_inv_id_app_assoc, ← NatTrans.comp_app, ← pre_map, hsrc]
      exact hnat
    have hgeom : simplicialGeometricWeakEquivalences (vertexFiberMap P.hom Q.hom φ.left φ.w v) := by
      have h1 : simplicialGeometricWeakEquivalences (eDom.hom ≫ curry (snd (pullback v q) X)) :=
        (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso eDom.hom _).2 (hfib v)
      rw [← hsq] at h1
      exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eCod.hom).1 h1
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hgeom)
  have hsec : RightFibrationSectionEquivalence φ :=
    ((rightFibrationPointwiseEquivalence_tfae φ hpR hqR).out 1 3).1 hpt
  obtain ⟨_, _, hpost⟩ := hsec (Over.mk (𝟙 B))
  let sDom : sectionSpace P.hom (𝟙 B) ≅ (ihom B).obj X :=
    mappingRightSectionIso (𝟙 B) X (𝟙 B) ≪≫ ihomPreIso (pullbackIdLeftIso (𝟙 B)) X
  let sCod : sectionSpace Q.hom (𝟙 B) ≅ (ihom E).obj X :=
    mappingRightSectionIso q X (𝟙 B) ≪≫ ihomPreIso (pullbackIdRightIso q) X
  have hB : (pullbackIdRightIso q).inv ≫ pullbackSourceMap q (Category.comp_id q) (𝟙 B) =
      q ≫ (pullbackIdLeftIso (𝟙 B)).inv := by
    apply pullback.hom_ext
    · simp [pullbackIdRightIso, pullbackIdLeftIso]
    · simp [pullbackIdRightIso, pullbackIdLeftIso]
  have hsqB : sectionSpacePostcompose P.hom Q.hom φ.left φ.w (𝟙 B) ≫ sCod.hom =
      sDom.hom ≫ (pre q).app X := by
    dsimp only [sDom, sCod, Iso.trans_hom, ihomPreIso]
    rw [← Category.assoc, mappingRightSectionIso_postcompose q (Category.comp_id q) X (𝟙 B),
      Category.assoc, Category.assoc, ← NatTrans.comp_app, ← pre_map,
      ← NatTrans.comp_app, ← pre_map, hB]
  obtain ⟨r, ⟨H⟩, ⟨K⟩⟩ := hpost
  refine ⟨sCod.inv ≫ r ≫ sDom.hom, ⟨{
    h := (sDom.inv ▷ Δ[1]) ≫ H.h ≫ sDom.hom
    h₀ := by
      rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, H.h₀, Category.assoc]
      have hg : (pre q).app X = sDom.inv ≫ sectionSpacePostcompose P.hom Q.hom φ.left φ.w (𝟙 B) ≫
          sCod.hom := by
        rw [hsqB, Iso.inv_hom_id_assoc]
      rw [hg]
      simp [Category.assoc]
    h₁ := by
      rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁, H.h₁]
      change sDom.inv ≫ 𝟙 _ ≫ sDom.hom = 𝟙 _
      rw [Category.id_comp, Iso.inv_hom_id]
    rel := by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨x, _⟩
      exact x.property.elim }⟩, ⟨{
    h := (sCod.inv ▷ Δ[1]) ≫ K.h ≫ sCod.hom
    h₀ := by
      rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, K.h₀, Category.assoc]
      have hg : (pre q).app X = sDom.inv ≫ sectionSpacePostcompose P.hom Q.hom φ.left φ.w (𝟙 B) ≫
          sCod.hom := by
        rw [hsqB, Iso.inv_hom_id_assoc]
      rw [hg]
      simp [Category.assoc]
    h₁ := by
      rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁, K.h₁]
      change sCod.inv ≫ 𝟙 _ ≫ sCod.hom = 𝟙 _
      rw [Category.id_comp, Iso.inv_hom_id]
    rel := by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨x, _⟩
      exact x.property.elim }⟩⟩

/-- If `q : E ⟶ B` is a left fibration and for every vertex `v : Δ[0] ⟶ B`
the constant diagonal `X ⟶ (ihom (pullback v q)).obj X` into a Kan complex `X`
is a geometric weak equivalence, then `(MonoidalClosed.pre q).app X` is a
geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_pre_of_leftFibrations_of_fiberDiagonal
    {E B X : SSet.{u}} [X.KanComplex] (q : E ⟶ B) (hq : leftFibrations q)
    (hfib : ∀ v : (Δ[0] : SSet.{u}) ⟶ B,
      simplicialGeometricWeakEquivalences (curry (snd (pullback v q) X))) :
    simplicialGeometricWeakEquivalences ((pre q).app X) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_pre_of_leftFibrations_of_fiberDiagonal q hq hfib)

/-- Book-predicate formulation of
`simplicialGeometricWeakEquivalences_pre_of_leftFibrations_of_fiberDiagonal`
for `IsLeftFibration q`. -/
theorem simplicialGeometricWeakEquivalences_pre_of_isLeftFibration_of_fiberDiagonal
    {E B X : SSet.{u}} [X.KanComplex] (q : E ⟶ B) (hq : IsLeftFibration q)
    (hfib : ∀ v : (Δ[0] : SSet.{u}) ⟶ B,
      simplicialGeometricWeakEquivalences (curry (snd (pullback v q) X))) :
    simplicialGeometricWeakEquivalences ((pre q).app X) :=
  simplicialGeometricWeakEquivalences_pre_of_leftFibrations_of_fiberDiagonal q
    ((isLeftFibration_iff_leftFibrations q).1 hq) hfib

end

end HigherToposTheory
