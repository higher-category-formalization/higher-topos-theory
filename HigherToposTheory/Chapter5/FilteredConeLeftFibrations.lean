module

public import HigherToposTheory.Chapter5.FilteredConeHomotopyPullbacks
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter5.Filtered
import all HigherToposTheory.Chapter4.CofinalPointedColimits
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.StrictFilteredRightCones
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.FilteredStageUnion
import all LeanFormalizations.Quasicategories.PosetNerveSubsets
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Filtered pullbacks of left fibrations

Adapted from `CompactObjectsHomotopyPullbacks` and
`FilteredLeftFibrationSquares` in the independently reviewed Book #937
stack at `02372b02f73a2cc8a8b231dffeba513293d7102c`. The strict stages are
the total spaces over the principal lower ideals and the supplied apex.
-/

public noncomputable section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

set_option maxHeartbeats 600000

universe u v

namespace HigherToposTheory

namespace FilteredCone

variable {J : Type u} [PartialOrder J]

private abbrev lowerIncl (j : J) : Set.Iic j ⥤ J :=
  (show Monotone (fun k : Set.Iic j ↦ k.val) from fun _ _ h ↦ h).functor

private abbrev lowerMap {i j : J} (f : i ⟶ j) : Set.Iic i ⥤ Set.Iic j :=
  (show Monotone (fun k : Set.Iic i ↦ (⟨k.val, k.property.trans (leOfHom f)⟩ : Set.Iic j))
    from fun _ _ h ↦ h).functor

private abbrev lowerStage (j : J) : Over (nerve J) :=
  Over.mk (nerveMap (lowerIncl j))

private abbrev lowerStages (J : Type u) [PartialOrder J] : J ⥤ Over (nerve J) where
  obj := lowerStage
  map f := Over.homMk (nerveMap (lowerMap f)) rfl
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

private def lowerCocone (J : Type u) [PartialOrder J] : Cocone (lowerStages J) where
  pt := Over.mk (𝟙 (nerve J))
  ι :=
    { app j := Over.homMk (nerveMap (lowerIncl j)) (Category.comp_id _)
      naturality i j f := by
        apply Over.OverMorphism.ext
        change nerveMap (lowerMap f) ≫ nerveMap (lowerIncl j) = nerveMap (lowerIncl i) ≫ 𝟙 _
        rw [Category.comp_id]
        rfl }

private def lowerIsColimit [CategoryTheory.IsFiltered J] : IsColimit (lowerCocone J) := by
  apply isColimitOfReflects (Over.forget _)
  apply evaluationJointlyReflectsColimits
  intro n
  apply Types.FilteredColimit.isColimitOf'
  · intro σ
    let top := Fin.last n.unop.len
    let τ : (nerve (Set.Iic (σ.obj top))).obj n :=
      (show Monotone (fun k : Fin (n.unop.len + 1) ↦
        (⟨σ.obj k, leOfHom (σ.map (homOfLE (Fin.le_last k)))⟩ : Set.Iic (σ.obj top)))
        from fun _ _ h ↦ leOfHom (σ.map (homOfLE h))).functor
    refine ⟨σ.obj top, τ, ?_⟩
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
  · intro i σ τ eq
    refine ⟨i, 𝟙 i, ?_⟩
    simp only [CategoryTheory.Functor.map_id, CategoryTheory.types_id_apply]
    let k := LeanFormalizations.Quasicategories.nerveSubsetInclusion (Set.Iic i)
    have hi : Mono (k.app n) := (NatTrans.mono_iff_mono_app k).1 (by dsimp [k]; infer_instance) n
    exact (mono_iff_injective (k.app n)).1 hi eq

variable {T : SSet.{u}} (r : nerve J ⟶ T)

private abbrev stageCocone : Cocone (lowerStages J ⋙ Over.map r) where
  pt := Over.mk r
  ι :=
    { app j := Over.homMk (nerveMap (lowerIncl j)) rfl
      naturality i j f := by
        apply Over.OverMorphism.ext
        change nerveMap (lowerMap f) ≫ nerveMap (lowerIncl j) = nerveMap (lowerIncl i) ≫ 𝟙 _
        rw [Category.comp_id]
        rfl }

private def stageIsColimit [CategoryTheory.IsFiltered J] : IsColimit (stageCocone r) := by
  refine (isColimitOfPreserves (Over.map r) (lowerIsColimit (J := J))).ofIsoColimit ?_
  refine Cocone.ext (Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ r = 𝟙 _ ≫ r
    rfl)) (fun j ↦ ?_)
  apply Over.OverMorphism.ext
  change nerveMap (lowerIncl j) ≫ 𝟙 _ = nerveMap (lowerIncl j)
  exact Category.comp_id _

private abbrev stages : WithTerminal J ⥤ Over T :=
  WithTerminal.lift (lowerStages J ⋙ Over.map r)
    (Z := Over.mk (𝟙 T))
    (fun j ↦ Over.homMk (nerveMap (lowerIncl j) ≫ r) (Category.comp_id _))
    (fun i j f ↦ by
      apply Over.OverMorphism.ext
      change nerveMap (lowerMap f) ≫ (nerveMap (lowerIncl j) ≫ r) =
        nerveMap (lowerIncl i) ≫ r
      rw [← Category.assoc]
      rfl)

/-- A strict diagram from the total spaces of the restrictions to the principal
lower ideals. At the added terminal object it uses the entire original cone. -/
private abbrev strictCone (E : Over T) : WithTerminal J ⥤ SSet.{u} :=
  stages r ⋙ Over.pullback E.hom ⋙ Over.forget E.left

private abbrev stageTotal (U E : Over T) : SSet.{u} := pullback U.hom E.hom

private def stageMap (U : Over T) {E E' : Over T} (f : E ⟶ E') :
    stageTotal U E ⟶ stageTotal U E' :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f.left)
    (by simp only [Category.assoc, CategoryTheory.Over.w, pullback.condition])

@[reassoc (attr := simp)]
private theorem stageMap_fst (U : Over T) {E E' : Over T} (f : E ⟶ E') :
    stageMap U f ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem stageMap_snd (U : Over T) {E E' : Over T} (f : E ⟶ E') :
    stageMap U f ≫ pullback.snd _ _ = pullback.snd _ _ ≫ f.left := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
private theorem baseMap_fst (E : Over T) {U V : Over T} (f : U ⟶ V) :
    ((Over.pullback E.hom).map f).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ f.left := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem baseMap_snd (E : Over T) {U V : Over T} (f : U ⟶ V) :
    ((Over.pullback E.hom).map f).left ≫ pullback.snd _ _ =
      pullback.snd _ _ := pullback.lift_snd _ _ _

/-- Postcomposition on each stage is the pullback of the specified map over
the original cone. -/
private def strictConeMap {E E' : Over T} (f : E ⟶ E') : strictCone r E ⟶ strictCone r E' where
  app j := stageMap ((stages r).obj j) f
  naturality i j g := by
    change ((Over.pullback E.hom).map ((stages r).map g)).left ≫ _ =
      _ ≫ ((Over.pullback E'.hom).map ((stages r).map g)).left
    apply pullback.hom_ext <;> simp

set_option backward.isDefEq.respectTransparency false in
private theorem strictConeMap_comp {E E' E'' : Over T} (f : E ⟶ E') (g : E' ⟶ E'') :
    strictConeMap r (f ≫ g) = strictConeMap r f ≫ strictConeMap r g := by
  ext j : 2
  apply pullback.hom_ext
  · change stageMap ((stages r).obj j) (f ≫ g) ≫ pullback.fst _ _ = (stageMap _ f ≫ stageMap _ g) ≫ _
    simp
  · change stageMap ((stages r).obj j) (f ≫ g) ≫ pullback.snd _ _ = (stageMap _ f ≫ stageMap _ g) ≫ _
    simp

section Filtered

variable [CategoryTheory.IsFiltered J]

private abbrev stagePullback (E : Over T) :=
  Over.pullback E.hom ⋙ Over.forget E.left

private def stageTotalCocone (E : Over T) : Cocone (WithTerminal.incl ⋙ strictCone r E) :=
  (stagePullback E).mapCocone (stageCocone r)

private def stageTotalIsColimit (E : Over T) : IsColimit (stageTotalCocone r E) := by
  let : (Over.pullback E.hom).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint E.hom
  exact isColimitOfPreserves (stagePullback E) (stageIsColimit r)

/-- The colimit of the stages over the original diagram is its actual
base restriction. -/
private def base (E : Over T) :
    colimit (WithTerminal.incl ⋙ strictCone r E) ≅ pullback E.hom r :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (stageTotalIsColimit r E) ≪≫ pullbackSymmetry r E.hom

@[reassoc]
private theorem base_ι (E : Over T) (j : J) :
    colimit.ι (WithTerminal.incl ⋙ strictCone r E) j ≫ (base r E).hom =
      ((Over.pullback E.hom).map ((stageCocone r).ι.app j)).left ≫
        (pullbackSymmetry r E.hom).hom :=
  (colimit.isColimit (WithTerminal.incl ⋙ strictCone r E)).comp_coconePointUniqueUpToIso_hom_assoc
    (stageTotalIsColimit r E) j _

@[reassoc]
private theorem base_ι_fst (E : Over T) (j : J) :
    colimit.ι (WithTerminal.incl ⋙ strictCone r E) j ≫ (base r E).hom ≫
      pullback.fst E.hom r = pullback.snd (nerveMap (lowerIncl j) ≫ r) E.hom := by
  rw [base_ι_assoc r E j, pullbackSymmetry_hom_comp_fst]
  exact pullback.lift_snd _ _ _

/-- The stage at the new terminal object is isomorphic to the total space of
the original fibration. -/
private abbrev apex (E : Over T) : (strictCone r E).obj WithTerminal.star ≅ E.left :=
  let : IsIso (pullback.snd (𝟙 T) E.hom) :=
    (IsPullback.of_hasPullback (𝟙 T) E.hom).isIso_snd_of_isIso
  @asIso _ _ _ _ (pullback.snd (𝟙 T) E.hom) this

/-- The two isomorphisms identify the strict colimit map with the actual
base-to-cone map, including its direction and both endpoints. -/
private theorem comparison (E : Over T) :
    withTerminalComparison (strictCone r E) ≫ (apex r E).hom =
      (base r E).hom ≫ pullback.fst E.hom r := by
  apply colimit.hom_ext
  intro j
  rw [ι_withTerminalComparison_assoc, base_ι_fst r E j]
  exact pullback.lift_snd _ _ _

/-- The strict filtered comparison computes the geometric weak equivalence on the same
base-to-cone inclusion. -/
private theorem withTerminalComparison_iff_baseInclusion (E : Over T) :
    simplicialGeometricWeakEquivalences (withTerminalComparison (strictCone r E)) ↔
      simplicialGeometricWeakEquivalences (pullback.fst E.hom r) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  change W _ ↔ W _
  rw [← W.postcomp_iff _ _ (W.of_isIso (apex r E).hom), comparison]
  exact W.precomp_iff _ _ (W.of_isIso (base r E).hom)

end Filtered

private theorem strictConeSquare {E₀ E₁ E₂ E₃ : Over T}
    {a : E₀ ⟶ E₁} {b : E₀ ⟶ E₂} {p : E₁ ⟶ E₃} {q : E₂ ⟶ E₃}
    (sq : CommSq a b p q) :
    CommSq (strictConeMap r a) (strictConeMap r b) (strictConeMap r p) (strictConeMap r q) :=
  ⟨by rw [← strictConeMap_comp, ← strictConeMap_comp, sq.w]⟩

private abbrev coneBase (J : Type u) [PartialOrder J] :=
  simplicialRightConeDiagram.app (nerve J)

private def stageVertex (j : WithTerminal J) :
    (Δ[0] : SSet.{u}) ⟶ ((stages (coneBase J)).obj j).left :=
  match j with
  | .of i => SSet.const (nerveEquiv.symm (⊤ : Set.Iic i))
  | .star => simplicialRightConePoint.app (nerve J)

private theorem stageVertex_cofinal (j : WithTerminal J) :
    IsCofinal (stageVertex j) := by
  cases j with
  | of i =>
    exact isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      ((isFinal_nerve_iff_nonempty_isTerminal (⊤ : Set.Iic i)).2
        ⟨Limits.isTerminalTop⟩).rightAnodyneExtensions_point)
  | star =>
    let e := OrdinaryRightCone.nerveIso J
    rw [show stageVertex (WithTerminal.star (C := J)) =
      SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex J)) ≫ e.hom from
      (OrdinaryRightCone.nerveIso_hom_apex J).symm]
    apply IsCofinal.comp _ (isCofinal_of_isIso e.hom)
    exact isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      ((isFinal_nerve_iff_nonempty_isTerminal (OrdinaryRightCone.apex J)).2
        ⟨OrdinaryRightCone.apexIsTerminal J⟩).rightAnodyneExtensions_point)

section Fiber

variable {T : SSet.{u}}

private abbrev strictFamilyFiber (E : Over T) (t : (Δ[0] : SSet.{u}) ⟶ T) :=
  ((Over.pullback t).obj E).left

private def strictFamilyFiberToStage (E U : Over T) (v : (Δ[0] : SSet.{u}) ⟶ U.left) :
    strictFamilyFiber E (v ≫ U.hom) ⟶ stageTotal U E :=
  pullback.lift (pullback.snd E.hom (v ≫ U.hom) ≫ v)
    (pullback.fst E.hom (v ≫ U.hom))
    ((Category.assoc _ _ _).trans (pullback.condition (f := E.hom) (g := v ≫ U.hom)).symm)

private theorem strictFamilyFiberToStage_weak (E U : Over T) (v : (Δ[0] : SSet.{u}) ⟶ U.left)
    (hE : leftFibrations E.hom) (hv : IsCofinal v) :
    simplicialGeometricWeakEquivalences (strictFamilyFiberToStage E U v) := by
  let V := Over.mk (v ≫ U.hom)
  let i : V ⟶ U := Over.homMk v rfl
  let e := pullbackSymmetry E.hom V.hom
  let m := ((Over.pullback E.hom).map i).left
  have hproj := leftFibrations.pullback_fst U.hom E.hom hE
  have hm := hv.of_isPullback_isSmooth (isPullback_overPullbackMap E.hom i).flip
    (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hproj))
  have he : strictFamilyFiberToStage E U v = e.hom ≫ m := by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst U.hom E.hom = _
      have h := baseMap_fst E i
      exact (pullback.lift_fst _ _ _).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (e.hom ≫ ·) h).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ v) (pullback.lift_fst _ _ _))))).symm
    · change pullback.lift _ _ _ ≫ pullback.snd U.hom E.hom = _
      exact (pullback.lift_snd _ _ _).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (e.hom ≫ ·) (baseMap_snd E i)).trans
            (pullback.lift_snd _ _ _))).symm
  rw [he]
  exact simplicialGeometricWeakEquivalences_of_isCofinal ((isCofinal_of_isIso _).comp hm)

private theorem strictFamilyFiberToStage_naturality {E E' U : Over T} (m : E ⟶ E')
    (v : (Δ[0] : SSet.{u}) ⟶ U.left) :
    ((Over.pullback (v ≫ U.hom)).map m).left ≫ strictFamilyFiberToStage E' U v =
      strictFamilyFiberToStage E U v ≫ stageMap U m := by
  let t := v ≫ U.hom
  have h₀ : ((Over.pullback t).map m).left ≫ pullback.fst E'.hom t =
      pullback.fst E.hom t ≫ m.left := pullback.lift_fst _ _ _
  have h₁ : ((Over.pullback t).map m).left ≫ pullback.snd E'.hom t =
      pullback.snd E.hom t := Over.w _
  let a := ((Over.pullback t).map m).left
  let b := strictFamilyFiberToStage E U v
  let b' := strictFamilyFiberToStage E' U v
  let c := stageMap U m
  have hb₀ : b ≫ pullback.fst U.hom E.hom = pullback.snd E.hom t ≫ v :=
    pullback.lift_fst _ _ _
  have hb₁ : b ≫ pullback.snd U.hom E.hom = pullback.fst E.hom t :=
    pullback.lift_snd _ _ _
  have hb₀' : b' ≫ pullback.fst U.hom E'.hom = pullback.snd E'.hom t ≫ v :=
    pullback.lift_fst _ _ _
  have hb₁' : b' ≫ pullback.snd U.hom E'.hom = pullback.fst E'.hom t :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · change (a ≫ b') ≫ pullback.fst U.hom E'.hom = (b ≫ c) ≫ pullback.fst U.hom E'.hom
    rw [Category.assoc, hb₀', ← Category.assoc, h₁, Category.assoc b, stageMap_fst, hb₀]
  · change (a ≫ b') ≫ pullback.snd U.hom E'.hom = (b ≫ c) ≫ pullback.snd U.hom E'.hom
    rw [Category.assoc, hb₁', h₀, Category.assoc b, stageMap_snd, ← Category.assoc, hb₁]

end Fiber


private theorem strictConeSquare_objectwise
    {E₀ E₁ E₂ E₃ : Over (simplicialRightCone (nerve J))}
    {a : E₀ ⟶ E₁} {b : E₀ ⟶ E₂} {p : E₁ ⟶ E₃} {q : E₂ ⟶ E₃}
    (sq : IsPullback a b p q) (h₀ : leftFibrations E₀.hom) (h₁ : leftFibrations E₁.hom)
    (h₂ : leftFibrations E₂.hom) (h₃ : leftFibrations E₃.hom) (hp : leftFibrations p.left)
    (j : WithTerminal J) :
    Nonempty (KanPullbackComparison (a := (strictConeMap (coneBase J) a).app j)
      (b := (strictConeMap (coneBase J) b).app j) (f := (strictConeMap (coneBase J) p).app j)
      (g := (strictConeMap (coneBase J) q).app j)) := by
  let U := (stages (coneBase J)).obj j
  let v := stageVertex j
  let t := v ≫ U.hom
  let F := Over.pullback t ⋙ Over.forget Δ[0]
  have hKan (E : Over (simplicialRightCone (nerve J))) (hE : leftFibrations E.hom) :
      (F.obj E).KanComplex := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    exact kanComplex_pullback_of_leftFibrations _ hE t
  let : (F.obj E₃).KanComplex := hKan E₃ h₃
  have hFib : Fibration (F.map p) := by
    apply fibration_of_isLeftFibration_of_kanComplex
    exact (isLeftFibration_iff_leftFibrations _).2
      (leftFibrations.of_isPullback (isPullback_overPullbackMap t p).flip hp)
  exact ⟨{
    apex := F.obj E₀
    left := F.obj E₁
    right := F.obj E₂
    base := F.obj E₃
    fst := F.map a
    snd := F.map b
    leftLeg := F.map p
    rightLeg := F.map q
    isPullback := F.map_isPullback sq
    kanLeft := hKan E₁ h₁
    kanRight := hKan E₂ h₂
    kanBase := hKan E₃ h₃
    fibration := hFib
    toApex := strictFamilyFiberToStage E₀ U v
    toLeft := strictFamilyFiberToStage E₁ U v
    toRight := strictFamilyFiberToStage E₂ U v
    toBase := strictFamilyFiberToStage E₃ U v
    fst_comm := strictFamilyFiberToStage_naturality a v
    snd_comm := strictFamilyFiberToStage_naturality b v
    left_comm := strictFamilyFiberToStage_naturality p v
    right_comm := strictFamilyFiberToStage_naturality q v
    weakApex := strictFamilyFiberToStage_weak E₀ U v h₀ (stageVertex_cofinal j)
    weakLeft := strictFamilyFiberToStage_weak E₁ U v h₁ (stageVertex_cofinal j)
    weakRight := strictFamilyFiberToStage_weak E₂ U v h₂ (stageVertex_cofinal j)
    weakBase := strictFamilyFiberToStage_weak E₃ U v h₃ (stageVertex_cofinal j) }⟩

/-- Closure of the original base comparison under a pullback of left
fibrations over the right cone on a filtered poset. -/
private theorem geometric_baseComparison_of_pullback_of_poset [CategoryTheory.IsFiltered J]
    {E₀ E₁ E₂ E₃ : Over (simplicialRightCone (nerve J))}
    {a : E₀ ⟶ E₁} {b : E₀ ⟶ E₂} {p : E₁ ⟶ E₃} {q : E₂ ⟶ E₃}
    (sq : IsPullback a b p q) (h₀ : leftFibrations E₀.hom) (h₁ : leftFibrations E₁.hom)
    (h₂ : leftFibrations E₂.hom) (h₃ : leftFibrations E₃.hom) (hp : leftFibrations p.left)
    (hc₁ : simplicialGeometricWeakEquivalences (pullback.fst E₁.hom (coneBase J)))
    (hc₂ : simplicialGeometricWeakEquivalences (pullback.fst E₂.hom (coneBase J)))
    (hc₃ : simplicialGeometricWeakEquivalences (pullback.fst E₃.hom (coneBase J))) :
    simplicialGeometricWeakEquivalences (pullback.fst E₀.hom (coneBase J)) := by
  let r := coneBase J
  apply (withTerminalComparison_iff_baseInclusion r E₀).1
  exact withTerminalComparison_weakEquivalence_of_homotopyPullback
    (strictConeSquare r sq.toCommSq) (strictConeSquare_objectwise sq h₀ h₁ h₂ h₃ hp)
    ((withTerminalComparison_iff_baseInclusion r E₁).2 hc₁)
    ((withTerminalComparison_iff_baseInclusion r E₂).2 hc₂)
    ((withTerminalComparison_iff_baseInclusion r E₃).2 hc₃)

/-- Cofinal reindexing leaves the geometric test on the given family unchanged. -/
private theorem geometric_baseInclusion_iff_cofinal_restriction {E C L K : SSet.{u}}
    (p : E ⟶ C) (hp : leftFibrations p)
    {t : L ⟶ K} (ht : IsCofinal t) (q : simplicialRightCone K ⟶ C) :
    simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd p q) (simplicialRightConeDiagram.app K)) ↔
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd p (simplicialRightConeFunctor.map t ≫ q))
          (simplicialRightConeDiagram.app L)) := by
  let r := simplicialRightConeFunctor.map t
  let a := simplicialRightConeDiagram.app L
  let b := simplicialRightConeDiagram.app K
  let F := Over.pullback p
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have h : t ≫ b = a ≫ r := simplicialRightConeDiagram.naturality t
  let top : Over.mk (a ≫ r ≫ q) ⟶ Over.mk (r ≫ q) := Over.homMk a rfl
  let bottom : Over.mk (b ≫ q) ⟶ Over.mk q := Over.homMk b rfl
  let left : Over.mk (a ≫ r ≫ q) ⟶ Over.mk (b ≫ q) :=
    Over.homMk t (by
      change t ≫ b ≫ q = a ≫ r ≫ q
      rw [← Category.assoc, h, Category.assoc])
  let right : Over.mk (r ≫ q) ⟶ Over.mk q := Over.homMk r rfl
  have hs : left ≫ bottom = top ≫ right := Over.OverMorphism.ext h
  have hF := congrArg (fun (f : Over.mk (a ≫ r ≫ q) ⟶ Over.mk q) ↦ (F.map f).left) hs
  simp only [F.map_comp, Over.comp_left] at hF
  have hl : W (F.map left).left :=
    geometric_pullbackMap_of_cofinal p hp left ht
  have hr : W (F.map right).left :=
    geometric_pullbackMap_of_cofinal p hp right
      (isCofinal_simplicialRightCone_map t)
  rw [geometric_rightConePullbackBaseInclusion_iff p q,
    geometric_rightConePullbackBaseInclusion_iff p (r ≫ q)]
  change W (F.map bottom).left ↔ W (F.map top).left
  calc
    W (F.map bottom).left ↔ W ((F.map left).left ≫ (F.map bottom).left) :=
      (W.precomp_iff _ _ hl).symm
    _ ↔ W ((F.map top).left ≫ (F.map right).left) := by rw [hF]
    _ ↔ W (F.map top).left := W.postcomp_iff _ _ hr

private theorem exists_cofinal_poset_for_corepresenting_comparison {K : SSet.{u}}
    {κ : Cardinal.{v}} (hK : IsKappaFiltered K κ) :
    ∃ (J : Type u) (_ : PartialOrder J) (_ : CategoryTheory.IsFiltered J)
      (i : nerve J ⟶ K), IsCofinal i := by
  have hω : HigherToposTheory.IsFiltered K := (isFiltered_iff K).2
    ⟨hK.1, fun {L} hL f ↦ by
      let : L.Finite := hL
      exact hK.2.2 (hasCardinalLT_of_finite L.N κ hK.2.1.aleph0_le) f⟩
  obtain ⟨J, hJ, i, hf, hi⟩ :=
    exists_cofinal_filteredPoset_of_cardinal_le (D := ULift.{u} ℕ) hω (by simp)
  exact ⟨J, hJ, isFiltered_poset_of_isKappaFiltered_nerve hf, i, hi⟩


/-- The base comparisons on the literal filtered cone are closed under a
strict pullback of left fibrations along a left fibration. -/
theorem geometric_baseComparison_of_pullback
    {C K : SSet.{u}} {κ : Cardinal.{v}} (hK : IsKappaFiltered K κ)
    (d : simplicialRightCone K ⟶ C)
    {E₀ E₁ E₂ E₃ : Over C}
    {a : E₀ ⟶ E₁} {b : E₀ ⟶ E₂} {p : E₁ ⟶ E₃} {q : E₂ ⟶ E₃}
    (sq : IsPullback a b p q) (h₀ : leftFibrations E₀.hom) (h₁ : leftFibrations E₁.hom)
    (h₂ : leftFibrations E₂.hom) (h₃ : leftFibrations E₃.hom) (hp : leftFibrations p.left)
    (hc₁ : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd E₁.hom d) (simplicialRightConeDiagram.app K)))
    (hc₂ : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd E₂.hom d) (simplicialRightConeDiagram.app K)))
    (hc₃ : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd E₃.hom d) (simplicialRightConeDiagram.app K))) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd E₀.hom d) (simplicialRightConeDiagram.app K)) := by
  obtain ⟨J, _, _, i, hi⟩ := exists_cofinal_poset_for_corepresenting_comparison hK
  let d' := simplicialRightConeFunctor.map i ≫ d
  apply (geometric_baseInclusion_iff_cofinal_restriction _ h₀ hi d).2
  exact geometric_baseComparison_of_pullback_of_poset (sq.map (Over.pullback d'))
    (leftFibrations.pullback_snd _ _ h₀) (leftFibrations.pullback_snd _ _ h₁)
    (leftFibrations.pullback_snd _ _ h₂) (leftFibrations.pullback_snd _ _ h₃)
    (leftFibrations.of_isPullback (isPullback_overPullbackMap d' p).flip hp)
    ((geometric_baseInclusion_iff_cofinal_restriction _ h₁ hi d).1 hc₁)
    ((geometric_baseInclusion_iff_cofinal_restriction _ h₂ hi d).1 hc₂)
    ((geometric_baseInclusion_iff_cofinal_restriction _ h₃ hi d).1 hc₃)

end FilteredCone

end HigherToposTheory
