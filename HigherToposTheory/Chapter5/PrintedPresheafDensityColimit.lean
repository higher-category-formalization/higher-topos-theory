module

public import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter1.SimplicialCones
import all HigherToposTheory.Chapter4.CofinalPointedColimits
import all HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter4.PointedMappingFibration
import all HigherToposTheory.Chapter4.PointedYonedaTransport
import all HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import all HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.PrintedPresheafDensity
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter3.CartesianInnerAnodynePullbacks
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.SmoothMaps
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne

/-!
# The density of the printed Yoneda embedding

[HTT Lemma 5.1.5.3, printed pp. 325–326](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=343).

Each evaluation of the canonical cone admits the left-fibration comparison
of Lemma 5.1.5.2. In the resulting double slice the representable part and
the cone extension both map by geometric weak equivalences into the
ambient overcategory pullback. For the first comparison, restrict to the
original identity of the undercategory on both sides and use properness.
For the second, the extension classifies the original cone and sends its
apex to the terminal identity of the overcategory. Smooth base change
then applies to this cofinal map.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u
namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem fullVertexImage_equivalence {C D : SSet.{u}} [D.Quasicategory] (f : C ⟶ D)
    (hf : SimplicialMap.IsFullyFaithful f) :
    SimplicialMap.IsCategoricalEquivalence (toFullVertexImage f) := by
  let q := toFullVertexImage f
  let i := (fullVertexImage f).ι
  refine (SimplicialMap.isGeometricEquivalence_iff q).2 ⟨?_, ?_⟩
  · apply (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory q).2
    intro x y
    change IsIso (homotopyHomMap q (x := x) (y := y) rfl rfl)
    let s := q.app (op ⦋0⦌) x
    let t := q.app (op ⦋0⦌) y
    have hComp :=
      homotopyHomMap_comp q i f (toFullVertexImage_ι f) (x := x) (y := y) (x' := s) (y' := t)
        rfl rfl rfl rfl
        (ConcreteCategory.congr_hom (NatTrans.congr_app (toFullVertexImage_ι f).symm (op ⦋0⦌)) x)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (toFullVertexImage_ι f).symm (op ⦋0⦌)) y)
    have hi : IsIso (homotopyHomMap i (x := s) (y := t) rfl rfl) :=
      (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory i).1
        (isFullyFaithful_fullSubcategory_ι _) s t
    have hf' : IsIso (homotopyHomMap f (x := x) (y := y)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (toFullVertexImage_ι f).symm (op ⦋0⦌)) x)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (toFullVertexImage_ι f).symm (op ⦋0⦌)) y)) := by
      change IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl)
      exact (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory f).1 hf x y
    let : IsIso (homotopyHomMap q (x := x) (y := y) rfl rfl ≫
        homotopyHomMap i (x := s) (y := t) rfl rfl) := hComp.symm ▸ hf'
    exact IsIso.of_isIso_comp_right _ (homotopyHomMap i (x := s) (y := t) rfl rfl)
  · change (SSet.mapHomotopyCategory q).EssSurj
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := surjective_toFullVertexImage_vertices f (SSet.HomotopyCategory.objEquiv y)
    exact ⟨SSet.HomotopyCategory.mk x, ⟨eqToIso (SSet.HomotopyCategory.objEquiv.injective hx)⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_cartesianPullback_of_equivalence {X Y A : SSet.{u}}
    [Y.Quasicategory] (p : X ⟶ Y) (g : A ⟶ Y)
    (hp : IsCartesianFibration p) (hg : SSet.categoricalEquivalences g) :
    SSet.categoricalEquivalences (pullback.fst p g) := by
  let F := MorphismProperty.factorizationData innerAnodyneExtensions innerFibrations g
  let : InnerFibration F.p := ⟨F.hp⟩
  let : F.Z.Quasicategory := quasicategory_of_innerFibration F.p
  have hi : SSet.categoricalEquivalences F.i := F.hi.categoricalEquivalence
  have h₂ : SSet.categoricalEquivalences F.p :=
    SSet.categoricalEquivalences.of_precomp F.i F.p hi (F.fac.symm ▸ hg)
  have h1 := categoricalEquivalences_pullback_innerAnodyne_cartesianFibration (pullback.snd p F.p) F.hi
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp)
  have h2 := (isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hp
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ h₂)).categoricalEquivalences
  let e := pullbackLeftPullbackSndIso p F.p F.i ≪≫ pullback.congrHom rfl F.fac
  have he : e.hom ≫ pullback.fst p g =
      pullback.fst (pullback.snd p F.p) F.i ≫ pullback.fst p F.p := by
    rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.map,
      pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
  apply (SSet.categoricalEquivalences.cancel_left_of_respectsIso e.hom (pullback.fst p g)).1
  rw [he]
  exact SSet.categoricalEquivalences.comp_mem _ _ h1 h2

open PointwiseKanExtension

set_option backward.isDefEq.respectTransparency false in
private theorem linkPostcomp_over_identity_isPullback {A B C T : SSet.{u}}
    {f : A ⟶ C} {g : A ⟶ B} {i : B ⟶ C} (h : f = g ≫ i) (v : T ⟶ C) :
    IsPullback (linkPostcomp ((Category.comp_id f).trans h) (Category.comp_id v))
      (linkProjection f v) (linkProjection i v) g := by
  let m := linkPostcomp ((Category.comp_id f).trans h) (Category.comp_id v)
  let π := simplicialOvercategoryProjection v
  have hπ : m ≫ pullback.fst π i = pullback.fst π f := by
    apply (simplicialOvercategoryHomEquiv v (relativeLink f v)).injective
    apply Subtype.ext
    rw [← linkEvaluation_on_probe, linkPostcomp_evaluation, Category.comp_id]
    rfl
  apply IsPullback.of_right (h₁₂ := pullback.fst π i) (v₁₃ := π) (h₂₂ := i)
  · rw [hπ, ← h]
    exact IsPullback.of_hasPullback π f
  · exact linkPostcomp_projection ..
  · exact IsPullback.of_hasPullback π i

private theorem categoricalEquivalences_linkPostcomp_over_identity {A B C T : SSet.{u}}
    [B.Quasicategory] [C.Quasicategory] {f : A ⟶ C} (g : A ⟶ B) (i : B ⟶ C)
    (h : f = g ≫ i) (hg : SSet.categoricalEquivalences g) (v : T ⟶ C) :
    SSet.categoricalEquivalences
      (linkPostcomp ((Category.comp_id f).trans h) (Category.comp_id v)) := by
  let π := simplicialOvercategoryProjection v
  let p := pullback.snd π i
  have hπ := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge π).1
    (isRightFibration_simplicialOvercategoryProjection v)).1
  have hp : IsCartesianFibration p := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hπ
  have hcop := categoricalEquivalences_cartesianPullback_of_equivalence p g hp hg
  let sq := linkPostcomp_over_identity_isPullback h v
  rw [← sq.isoPullback_hom_fst]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) hcop


private abbrev pointUnderObj {C : SSet.{u}} (x : C _⦋0⦌) :=
  simplicialUndercategory (SSet.const x : Δ[0] ⟶ C)

private abbrev pointUnderProjection {C : SSet.{u}} (x : C _⦋0⦌) :=
  simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ C)

private def pointUnderPostcomp {C D : SSet.{u}} (f : C ⟶ D) (x : C _⦋0⦌) :
    pointUnderObj x ⟶ pointUnderObj (f.app (op ⦋0⦌) x) :=
  simplicialUndercategoryChange
    (r := SSet.const (f.app (op ⦋0⦌) x)) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    (𝟙 _) f (by rw [Category.id_comp, SSet.const_comp])

private theorem pointUnderPostcomp_projection {C D : SSet.{u}} (f : C ⟶ D) (x : C _⦋0⦌) :
    pointUnderPostcomp f x ≫ pointUnderProjection (f.app (op ⦋0⦌) x) =
      pointUnderProjection x ≫ f :=
  simplicialUndercategoryChange_projection ..

private theorem pointUnderPostcomp_family {C D K : SSet.{u}} (f : C ⟶ D) (x : C _⦋0⦌)
    (t : K ⟶ pointUnderObj x) :
    (simplicialUndercategoryHomEquiv (SSet.const (f.app (op ⦋0⦌) x)) K
      (t ≫ pointUnderPostcomp f x)).val =
    (simplicialUndercategoryHomEquiv (SSet.const x) K t).val ≫ f := by
  rw [pointUnderPostcomp, simplicialUndercategoryHomEquiv_change, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

private abbrev pointUnderId {C : SSet.{u}} (x : C _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ pointUnderObj x :=
  SSet.const (simplicialUndercategoryIdVertex x)

private theorem pointUnderId_family {C : SSet.{u}} (x : C _⦋0⦌) :
    (simplicialUndercategoryHomEquiv (SSet.const x) Δ[0] (pointUnderId x)).val = SSet.const x := by
  rw [simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv, simplicialUndercategoryIdVertex, Equiv.apply_symm_apply]

private theorem pointUnderId_projection {C : SSet.{u}} (x : C _⦋0⦌) :
    pointUnderId x ≫ pointUnderProjection x = SSet.const x := by
  rw [simplicialUndercategoryProjection_homEquiv, pointUnderId_family, SSet.comp_const]

private theorem pointUnderPostcomp_identity {C D : SSet.{u}} (f : C ⟶ D) (x : C _⦋0⦌) :
    pointUnderId x ≫ pointUnderPostcomp f x = pointUnderId (f.app (op ⦋0⦌) x) := by
  apply (simplicialUndercategoryHomEquiv (SSet.const _) Δ[0]).injective
  apply Subtype.ext
  rw [pointUnderPostcomp_family, pointUnderId_family, pointUnderId_family, SSet.const_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem fullSubcategory_pointUnder_isPullback {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌) :
    IsPullback (pointUnderPostcomp (fullSubcategory C P).ι x) (pointUnderProjection x)
      (pointUnderProjection ((fullSubcategory C P).ι.app (op ⦋0⦌) x))
      (fullSubcategory C P).ι := by
  let C₀ := fullSubcategory C P
  let i := C₀.ι
  let x' := i.app (op ⦋0⦌) x
  refine IsPullback.mk' (pointUnderPostcomp_projection i x) ?_ ?_
  · intro T f g hfg _
    apply (simplicialUndercategoryHomEquiv (SSet.const x) T).injective
    apply Subtype.ext
    apply (cancel_mono i).1
    rw [← pointUnderPostcomp_family i x f, ← pointUnderPostcomp_family i x g, hfg]
  · intro T f g hfg
    let w := (simplicialUndercategoryHomEquiv (SSet.const x') T f).val
    have hleft : simplicialJoinInl (Δ[0] : SSet.{u}) T ≫ w = SSet.const x ≫ i := by
      rw [SSet.const_comp]
      exact (simplicialUndercategoryHomEquiv (SSet.const x') T f).property
    have hright : simplicialJoinInr (Δ[0] : SSet.{u}) T ≫ w = g ≫ i := by
      rw [← simplicialUndercategoryProjection_homEquiv]
      exact hfg
    have hrange {T' : SSet.{u}} (k : T' ⟶ C₀.toSSet) :
        SSet.Subcomplex.range (k ≫ i) ≤ C₀ :=
      (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
    let l := SSet.Subcomplex.lift w (simplicialJoin_range_le_fullSubcategory P w
      (hleft ▸ hrange (SSet.const x)) (hright ▸ hrange g))
    have hl : l ≫ i = w := SSet.Subcomplex.lift_ι _ _
    have hl₀ : simplicialJoinInl Δ[0] T ≫ l = SSet.const x :=
      (cancel_mono i).1 (by rw [Category.assoc, hl, hleft])
    have hl₁ : simplicialJoinInr Δ[0] T ≫ l = g :=
      (cancel_mono i).1 (by rw [Category.assoc, hl, hright])
    let t := (simplicialUndercategoryHomEquiv (SSet.const x) T).symm ⟨l, hl₀⟩
    have ht : (simplicialUndercategoryHomEquiv (SSet.const x) T t).val = l := by
      rw [Equiv.apply_symm_apply]
    refine ⟨t, ?_, ?_⟩
    · apply (simplicialUndercategoryHomEquiv (SSet.const x') T).injective
      apply Subtype.ext
      rw [pointUnderPostcomp_family, ht, hl]
    · rw [simplicialUndercategoryProjection_homEquiv, ht, hl₁]

private theorem geometric_pullbackMap_of_initial_points {B E L : SSet.{u}}
    {p : E ⟶ B} (hp : rightFibrations p) (f : L ⟶ B)
    (t : (Δ[0] : SSet.{u}) ⟶ L)
    (ht : leftAnodyneExtensions t) (htf : leftAnodyneExtensions (t ≫ f)) :
    simplicialGeometricWeakEquivalences (pullback.fst p f) := by
  let a : Over.mk (t ≫ f) ⟶ Over.mk f := Over.homMk t rfl
  let b : Over.mk f ⟶ Over.mk (𝟙 B) := Over.homMk f (Category.comp_id _)
  have hp' : smoothMaps (SSet.opFunctor.map p) := (isProper_iff_smoothMaps_op _).1
    (isProper_of_isRightFibration ((isRightFibration_iff_rightFibrations _).2 hp))
  have ha := simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _ ((smoothMaps_op_iff_preserves_leftAnodyne p).1 hp' a ht))
  have hab := simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _
      ((smoothMaps_op_iff_preserves_leftAnodyne p).1 hp' (a ≫ b) htf))
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hb : simplicialGeometricWeakEquivalences (((Over.pullback p).map b).left) := by
    apply (simplicialGeometricWeakEquivalences.precomp_iff _ _ ha).1
    rw [← Over.comp_left, ← Functor.map_comp]
    exact hab
  let e : Arrow.mk (((Over.pullback p).map b).left) ≅ Arrow.mk (pullback.fst p f) :=
    Arrow.isoMk (pullbackSymmetry f p) (asIso (pullback.snd (𝟙 _) p)) (by
      change (pullbackSymmetry f p).hom ≫ pullback.fst p f =
        ((Over.pullback p).map b).left ≫ pullback.snd (𝟙 _) p
      rw [pullbackSymmetry_hom_comp_fst]
      exact (pullback.lift_snd _ _ _).symm)
  exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff e).1 hb

private theorem pointUnderId_leftAnodyne {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    leftAnodyneExtensions (pointUnderId x) :=
  (isInitial_simplicialUndercategoryIdVertex x).leftAnodyneExtensions_point

set_option backward.isDefEq.respectTransparency false in
/-- In the double slice of the printed density proof, the inclusion of
representable intermediate vertices gives a geometric equivalence with the
ambient double slice. The proof retains the inclusion on both legs. -/
private theorem geometric_fullSubcategory_doubleSlice {C Y : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌)
    (p : Y ⟶ C) (hp : rightFibrations p) :
    let i := (fullSubcategory C P).ι
    let a := pullback.fst p i
    let b := pullback.snd p i
    let t := pointUnderProjection (i.app (op ⦋0⦌) x)
    simplicialGeometricWeakEquivalences (((Over.pullback t).map
      (Over.homMk a (pullback.condition : a ≫ p = b ≫ i) :
        Over.mk (b ≫ i) ⟶ Over.mk p)).left) := by
  dsimp only
  let i := (fullSubcategory C P).ι
  let x' := i.app (op ⦋0⦌) x
  let t := pointUnderProjection x'
  let a := pullback.fst p i
  let b := pullback.snd p i
  let J : Over.mk (b ≫ i) ⟶ Over.mk p :=
    Over.homMk a (pullback.condition : a ≫ p = b ≫ i)
  let F := ((Over.pullback t).map J).left
  let o := pullback.fst (b ≫ i) t
  let w := pullback.snd (b ≫ i) t
  let e := pullback.fst t i
  let g := pullback.snd t i
  let j := pullback.lift w (o ≫ b)
    ((pullback.condition : o ≫ (b ≫ i) = w ≫ t).symm.trans (Category.assoc _ _ _).symm)
  have hje : j ≫ e = w := pullback.lift_fst _ _ _
  have hjg : j ≫ g = o ≫ b := pullback.lift_snd _ _ _
  have hA : IsPullback j o g b := by
    apply IsPullback.of_right (h₁₂ := e) (v₁₃ := t) (h₂₂ := i)
    · rw [hje]
      exact (IsPullback.of_hasPullback (b ≫ i) t).flip
    · exact hjg
    · exact IsPullback.of_hasPullback t i
  have hOuter := hA.flip.paste_horiz (IsPullback.of_hasPullback p i)
  have hF₀ : F ≫ pullback.fst p t = o ≫ a := pullback.lift_fst _ _ _
  have hF₁ : F ≫ pullback.snd p t = w := pullback.lift_snd _ _ _
  have hSq : IsPullback F j (pullback.snd p t) e := by
    apply IsPullback.of_right (h₁₂ := pullback.fst p t) (v₁₃ := p) (h₂₂ := t)
    · rw [hF₀]
      have heq : g ≫ i = e ≫ t := pullback.condition.symm
      exact (congrArg (IsPullback (o ≫ a) j p ·) heq).mp hOuter
    · rw [hF₁, hje]
    · exact IsPullback.of_hasPullback p t
  have hPb : rightFibrations (pullback.snd p t) := rightFibrations.of_isPullback
    (IsPullback.of_hasPullback p t) hp
  let dIso := (fullSubcategory_pointUnder_isPullback P x).isoPullback
  let d := pointUnderId x ≫ dIso.hom
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := inferInstance
  have hd : leftAnodyneExtensions d := leftFibrations.llp.comp_mem _ _
    (pointUnderId_leftAnodyne x) (leftFibrations.llp.of_isIso dIso.hom)
  have hde : d ≫ e = pointUnderId x' := by
    rw [Category.assoc, (fullSubcategory_pointUnder_isPullback P x).isoPullback_hom_fst,
      pointUnderPostcomp_identity]
  have he : leftAnodyneExtensions (d ≫ e) := hde.symm ▸ pointUnderId_leftAnodyne x'
  have hGeom := geometric_pullbackMap_of_initial_points hPb e d hd he
  change simplicialGeometricWeakEquivalences F
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso hSq.isoPullback.inv,
    hSq.isoPullback_inv_fst]
  exact hGeom


private abbrev pointSlice {S : SSet.{u}} (y : S _⦋0⦌) :=
  simplicialOvercategory (SSet.const y : Δ[0] ⟶ S)

private abbrev pointSliceProjection {S : SSet.{u}} (y : S _⦋0⦌) :=
  simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ S)

private def extendToSlice {S K : SSet.{u}} {y : S _⦋0⦌} (a : K ⟶ pointSlice y) :
    simplicialRightCone K ⟶ pointSlice y :=
  simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ pointOvercategoryCone y

set_option backward.isDefEq.respectTransparency false in
private theorem extendToSlice_base {S K : SSet.{u}} {y : S _⦋0⦌}
    (a : K ⟶ pointSlice y) :
    simplicialRightConeDiagram.app K ≫ extendToSlice a = a := by
  change simplicialJoinInl K Δ[0] ≫ _ = _
  rw [extendToSlice, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    pointOvercategoryCone_zero, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem extendToSlice_apex {S K : SSet.{u}} {y : S _⦋0⦌}
    (a : K ⟶ pointSlice y) :
    simplicialRightConePoint.app K ≫ extendToSlice a = actualPointOvercategoryIdentity y := by
  change simplicialJoinInr K Δ[0] ≫ _ = _
  rw [extendToSlice, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    pointOvercategoryCone_one]

set_option backward.isDefEq.respectTransparency false in
private theorem extendToSlice_projection {S K : SSet.{u}} {y : S _⦋0⦌}
    (a : K ⟶ pointSlice y) :
    extendToSlice a ≫ pointSliceProjection y =
      (simplicialOvercategoryHomEquiv (SSet.const y : Δ[0] ⟶ S) K a).val := by
  rw [extendToSlice, Category.assoc, pointOvercategoryCone_projection]
  have h := simplicialOvercategoryHomEquiv_naturality (SSet.const y : Δ[0] ⟶ S)
    a (𝟙 (pointSlice y))
  rw [Category.comp_id] at h
  exact h.symm

private theorem actualPointOvercategoryIdentity_rightAnodyne {S : SSet.{u}} [S.Quasicategory]
    (y : S _⦋0⦌) : IsRightAnodyne (actualPointOvercategoryIdentity y) := by
  let e := simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S)
  have hp := (isFinal_pointOvercategoryIdentity y).rightAnodyneExtensions_point
  apply (isRightAnodyne_iff_rightAnodyneExtensions _).2
  unfold actualPointOvercategoryIdentity
  exact rightFibrations.llp.comp_mem _ _ hp (rightFibrations.llp.of_isIso e.inv)

private theorem extendToSlice_cofinal {S K : SSet.{u}} [S.Quasicategory] {y : S _⦋0⦌}
    (a : K ⟶ pointSlice y) : IsCofinal (extendToSlice a) := by
  apply (isCofinal_comp_iff_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint K) _).1
  rw [extendToSlice_apex]
  exact isCofinal_of_isRightAnodyne (actualPointOvercategoryIdentity_rightAnodyne y)

private def restrictionToSlice {S K : SSet.{u}} {y : S _⦋0⦌}
    (a : K ⟶ pointSlice y) :
    Over.mk (a ≫ pointSliceProjection y) ⟶ Over.mk (pointSliceProjection y) :=
  Over.homMk a rfl

private theorem geometric_coneRestriction_of_sliceRestriction {S K E : SSet.{u}} [S.Quasicategory]
    {y : S _⦋0⦌} (a : K ⟶ pointSlice y)
    (p : E ⟶ S) (hp : leftFibrations p)
    (h : simplicialGeometricWeakEquivalences (((Over.pullback p).map (restrictionToSlice a)).left)) :
    let q := (simplicialOvercategoryHomEquiv (SSet.const y : Δ[0] ⟶ S) K a).val
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p q) (simplicialRightConeDiagram.app K)) := by
  dsimp only
  let q := (simplicialOvercategoryHomEquiv (SSet.const y : Δ[0] ⟶ S) K a).val
  let π := pointSliceProjection y
  let j := simplicialRightConeDiagram.app K
  have hbase : j ≫ q = a ≫ π := (simplicialOvercategoryProjection_homEquiv ..).symm
  let i : Over.mk (j ≫ q) ⟶ Over.mk q := Over.homMk j rfl
  let e : Over.mk q ⟶ Over.mk π := Over.homMk (extendToSlice a) (extendToSlice_projection a)
  let r : Over.mk (j ≫ q) ⟶ Over.mk π := Over.homMk a hbase.symm
  have hr : i ≫ e = r := Over.OverMorphism.ext (extendToSlice_base a)
  have he := geometric_pullbackMap_of_cofinal p hp e (extendToSlice_cofinal a)
  have hR : simplicialGeometricWeakEquivalences (((Over.pullback p).map r).left) := by
    let d : Over.mk (j ≫ q) ≅ Over.mk (a ≫ π) := Over.isoMk (Iso.refl _) (by exact hbase.symm)
    have hd : d.hom ≫ restrictionToSlice a = r := Over.OverMorphism.ext (Category.id_comp _)
    rw [← hd, Functor.map_comp, Over.comp_left, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact h
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  apply (geometric_rightConePullbackBaseInclusion_iff p q).2
  change simplicialGeometricWeakEquivalences (((Over.pullback p).map i).left)
  apply (simplicialGeometricWeakEquivalences.postcomp_iff _ _ he).1
  rw [← Over.comp_left, ← Functor.map_comp, hr]
  exact hR


open PointwiseKanExtension

/-- The actual Yoneda vertices, regarded as a property in the homotopy category. -/
abbrev printedYonedaRepresentativeVertices (A : SSet.{u}) : ObjectProperty (printedPresheaves A).HomotopyCategory :=
  fun y ↦ SSet.HomotopyCategory.objEquiv y ∈ Set.range ((printedYonedaEmbedding A).app (op ⦋0⦌))

private abbrev repIndex (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :=
  relativeLink (printedYonedaRepresentables A).ι (SSet.const X : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A)

private abbrev repSliceProjection (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    repIndex A X ⟶ simplicialOvercategory (SSet.const X : Δ[0] ⟶ printedPresheaves A) :=
  pullback.fst _ _

private theorem printedYonedaRepresentableEvaluation_geometric (A : SSet.{u})
    (X : (printedPresheaves A) _⦋0⦌) (x : A _⦋0⦌) :
    let f := printedYonedaRepresentableCone A X ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection f)
        (simplicialRightConeDiagram.app (repIndex A X))) := by
  let C := printedPresheaves A
  let i := (printedYonedaRepresentables A).ι
  let K := repIndex A X
  let j := simplicialRightConeDiagram.app K
  let c := printedYonedaRepresentableCone A X
  let a := repSliceProjection A X
  let y := printedYonedaVertex x
  let p := pointUnderProjection y
  let ev := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
  let f := c ≫ ev
  let T : Over spaces.{u} := Over.mk pointedSpacesProjection
  have hp : leftFibrations p :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have ha : simplicialGeometricWeakEquivalences (((Over.pullback p).map (restrictionToSlice a)).left) := by
    let z := (toFullVertexImage (printedYonedaEmbedding A)).app (op ⦋0⦌) (ULift.up x)
    let t := simplicialOvercategoryProjection (SSet.const X : Δ[0] ⟶ C)
    let b := pullback.snd t i
    let J : Over.mk (b ≫ i) ⟶ Over.mk t := Over.homMk a pullback.condition
    have ht := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection
      (SSet.const X : Δ[0] ⟶ C))
    have hz : i.app (op ⦋0⦌) z = y :=
      congrArg (fun m : (SSet.uliftFunctor.{u+1,u}).obj A ⟶ C ↦ m.app (op ⦋0⦌) (ULift.up x))
        (toFullVertexImage_ι (printedYonedaEmbedding A))
    have hAux (s : C _⦋0⦌) (he : s = i.app (op ⦋0⦌) z) :
        simplicialGeometricWeakEquivalences (((Over.pullback (pointUnderProjection s)).map J).left) := by
      subst s
      exact geometric_fullSubcategory_doubleSlice (printedYonedaRepresentativeVertices A) z t ht
    let e : Over.mk (a ≫ t) ≅ Over.mk (b ≫ i) :=
      Over.isoMk (Iso.refl K) ((Category.id_comp _).trans pullback.condition.symm)
    have he : e.hom ≫ J = restrictionToSlice a := Over.OverMorphism.ext (Category.id_comp _)
    rw [← he, Functor.map_comp, Over.comp_left, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact hAux y hz.symm
  have hcone := geometric_coneRestriction_of_sliceRestriction a p hp ha
  let P := Over.mk p
  let D := (Over.pullback ev).obj T
  have hEval : LeftFibrationCovariantZigzag P D := printedYonedaEvaluation_corepresentable x
  have hf : leftFibrations ((Over.pullback f).obj T).hom :=
    leftFibration_pullback (P := T) leftFibrations_pointedSpacesProjection f
  have hz : LeftFibrationCovariantZigzag ((Over.pullback c).obj P) ((Over.pullback f).obj T) :=
    Relation.EqvGen.trans _ _ _ (zigzag_pullback c hEval)
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp c ev).app T).symm hf)
  have hEq := hz.geometric_restriction_iff j
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at hEq
  change simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p c) j) ↔
    simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd pointedSpacesProjection f) j) at hEq
  change simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p c) j) at hcone
  exact hEq.1 hcone

/-- The literal cone of representables over a presheaf is a colimit. -/
theorem isColimitDiagram_printedYonedaRepresentableCone (A : SSet.{u})
    (X : (printedPresheaves A) _⦋0⦌) :
    IsColimitDiagram (printedYonedaRepresentableCone A X) := by
  let c := printedYonedaRepresentableCone A X
  have h (s : ((SSet.uliftFunctor.{u+1,u}).obj A.op) _⦋0⦌) :
      IsColimitDiagram (c ≫ evalAtVertex s spaces.{u}) := by
    obtain ⟨s, rfl⟩ := ULift.up_surjective s
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective s
    exact isColimitDiagram_of_geometric_pointedBaseInclusion _
      (printedYonedaRepresentableEvaluation_geometric A X x)
  exact (isColimitDiagram_functorSimplicialSet_iff c
    (fun s ↦ ⟨c ≫ evalAtVertex s spaces.{u}, (Category.assoc _ _ _).symm, h s⟩)).2 h



/-- The literal map between the two slices is a categorical equivalence
for any original simplicial set. -/
theorem categoricalEquivalences_printedYonedaDensityToRepresentables_any (A : SSet.{u})
    (X : (printedPresheaves A) _⦋0⦌) :
    SSet.categoricalEquivalences (printedYonedaDensityToRepresentables A X) := by
  let j := printedYonedaEmbedding A
  let i := (printedYonedaRepresentables A).ι
  let q := toFullVertexImage j
  have h := fullVertexImage_equivalence j (printedYonedaEmbedding_isFullyFaithful A)
  exact categoricalEquivalences_linkPostcomp_over_identity q i (toFullVertexImage_ι j).symm
    h.categoricalEquivalences (SSet.const X : Δ[0] ⟶ printedPresheaves A)

/-- **HTT Lemma 5.1.5.3.** For an arbitrary small simplicial set, the
canonical joined evaluation of the original Yoneda slice is a colimit. -/
theorem isColimitDiagram_printedYonedaDensityCone (A : SSet.{u})
    (X : (printedPresheaves A) _⦋0⦌) :
    IsColimitDiagram (printedYonedaDensityCone A X) := by
  have h := isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_printedYonedaDensityToRepresentables_any A X))
  have hc := (isColimitDiagram_restrict_iff h (printedYonedaRepresentableCone A X)).1
    (isColimitDiagram_printedYonedaRepresentableCone A X)
  change IsColimitDiagram (simplicialRightConeFunctor.map (printedYonedaDensityToRepresentables A X) ≫
    printedYonedaRepresentableCone A X) at hc
  exact congrArg (fun c : simplicialRightCone (printedYonedaDensityIndex A X) ⟶ printedPresheaves A ↦
    IsColimitDiagram c) (printedYonedaDensityToRepresentables_evaluation A X) ▸ hc

/-- The identity is pointwise left Kan from the original full subcategory
of representables. -/
theorem printedYonedaRepresentable_isPointwiseLeftKan_id (A : SSet.{u}) :
    FullInclusionKanExtension.IsPointwiseLeftKan (printedYonedaRepresentativeVertices A) (𝟙 (printedPresheaves A)) := by
  intro X
  rw [inducedCommaCone, Category.comp_id]
  have hc (v : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A) (hv : v = SSet.const X) :
      IsColimitDiagram (linkEvaluation (printedYonedaRepresentables A).ι v) := by
    subst v
    exact isColimitDiagram_printedYonedaRepresentableCone A X
  exact hc _ (SSet.yonedaEquiv_symm_zero X)

end
end HigherToposTheory
end
