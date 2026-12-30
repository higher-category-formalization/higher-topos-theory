module

public import HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
public import HigherToposTheory.Chapter3.MarkedStraighteningRestriction
public import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
public import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import HigherToposTheory.Chapter3.TerminalCartesianHomotopyInverse
public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

open CategoryTheory Limits MorphismProperty SSet HomotopicalAlgebra
open scoped Simplicial

public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

private def pointUnstraighteningIso :
    coherentMarkedUnstraighteningFunctor straighteningPointIdentity.{u} ⋙ Over.forget _ ≅
      MarkedSimplicialPresheafDiagram.evaluate straighteningPointObject.{u} ⋙
        originalMarkedPointUnstraighteningFunctor.{u} :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight pointEval.{u}.asEquivalence.unitIso _ ≪≫
    Functor.associator _ _ _

private def restrictionEvaluationIso {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (x : B) :
    restrict i ⋙ MarkedSimplicialPresheafDiagram.evaluate x ≅
      MarkedSimplicialPresheafDiagram.evaluate (i.obj x) :=
  NatIso.ofComponents (fun F ↦ Iso.refl (F.value (i.obj x))) (fun {F G} f ↦ by
    change component ((restrict i).map f) x ≫ 𝟙 _ = 𝟙 _ ≫ component f (i.obj x)
    rw [Category.comp_id, Category.id_comp]
    apply MarkedSSet.hom_ext
    exact SimplicialPresheafDiagram.restrict_component i f.hom x)

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
  (s : straighteningBasePoint.{u} ⟶ S) (φ : coherentRealization.obj S ⟶ B)

private theorem iff_of_square {C : Type*} [Category* C]
    (W : MorphismProperty C) [W.HasTwoOutOfThreeProperty]
    {A B C' D : C} {f : A ⟶ B} {g : C' ⟶ D} {l : A ⟶ C'} {r : B ⟶ D}
    (hl : W l) (hr : W r) (h : f ≫ r = l ≫ g) :
    W f ↔ W g := by
  exact ⟨fun hf ↦ W.of_precomp _ _ hl (h ▸ W.comp_mem _ _ hf hr),
    fun hg ↦ W.of_postcomp _ _ hr (h.symm ▸ W.comp_mem _ _ hl hg)⟩

private theorem absolute_mem_of_iso {A B : MarkedSSet.{u}} (f : A ⟶ B) [IsIso f] :
    absoluteCartesianEquivalences f :=
  isCartesianEquivalence_of_isIso (overPointFunctor.map f)

/-- The strict marked vertex fiber of original unstraightening is the original
point right adjoint applied to the value at the vertex's label. -/
def coherentMarkedUnstraighteningVertexFiberIso :
    (coherentMarkedUnstraighteningFunctor φ ⋙ Over.pullback (sharp.map s)) ⋙ Over.forget _ ≅
      MarkedSimplicialPresheafDiagram.evaluate
        ((coherentRealization.map s ≫ φ).obj straighteningPointObject) ⋙
        originalMarkedPointUnstraighteningFunctor.{u} :=
  Functor.isoWhiskerRight (coherentMarkedUnstraighteningRestriction s φ) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ pointUnstraighteningIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictionEvaluationIso _ _) _

/-- The weak-equivalence test on the actual induced map of vertex fibers. -/
theorem coherentMarkedUnstraighteningVertexFiber_cartesianEquivalences_iff
    {F G : MarkedSimplicialPresheafDiagram B} (p : F ⟶ G) :
    absoluteCartesianEquivalences
      (((Over.pullback (sharp.map s)).map ((coherentMarkedUnstraighteningFunctor φ).map p)).left) ↔
    absoluteCartesianEquivalences (originalMarkedPointUnstraighteningFunctor.map
      (component p ((coherentRealization.map s ≫ φ).obj straighteningPointObject))) := by
  let i := coherentMarkedUnstraighteningVertexFiberIso s φ
  let L := (coherentMarkedUnstraighteningFunctor φ ⋙ Over.pullback (sharp.map s)) ⋙ Over.forget _
  let R := MarkedSimplicialPresheafDiagram.evaluate
    ((coherentRealization.map s ≫ φ).obj straighteningPointObject) ⋙ originalMarkedPointUnstraighteningFunctor
  change absoluteCartesianEquivalences (L.map p) ↔ absoluteCartesianEquivalences (R.map p)
  exact iff_of_square absoluteCartesianEquivalences
    (absolute_mem_of_iso (i.app F).hom) (absolute_mem_of_iso (i.app G).hom)
    (i.hom.naturality p)

private def pointSliceIso (X : MarkedSSetOver straighteningBasePoint.{u}) :
    X ≅ overPointFunctor.obj X.left :=
  Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)

private theorem absoluteCartesianEquivalences_iff_overPoint
    {X Y : MarkedSSetOver straighteningBasePoint.{u}} (f : X ⟶ Y) :
    absoluteCartesianEquivalences f.left ↔ IsCartesianEquivalence f := by
  change cartesianEquivalences _ (overPointFunctor.map f.left) ↔ cartesianEquivalences _ f
  exact iff_of_square (cartesianEquivalences _)
    (isCartesianEquivalence_of_isIso (pointSliceIso X).inv)
    (isCartesianEquivalence_of_isIso (pointSliceIso Y).inv)
    (Over.OverMorphism.ext (by
      change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
      simp))

private abbrev naturalVertexFiber {A : SSet.{u}} (p : A ⟶ S) (hp : IsCartesianFibration p) :=
  MarkedSSetOver.mk
    (natural (pullback.snd p s) (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p s) hp))
    (pullback.snd p s)

private def naturalVertexFiberIso {A : SSet.{u}} (p : A ⟶ S) (hp : IsCartesianFibration p) :
    naturalVertexFiber s p hp ≅ (Over.pullback (sharp.map s)).obj (MarkedSSetOver.mk (natural p hp) p) := by
  let pb := isPullback_naturalHom_of_isPullback (IsPullback.of_hasPullback p s) hp
  exact Over.isoMk pb.isoPullback pb.isoPullback_hom_snd

private theorem cartesianEquivalence_iff_absoluteCartesianEquivalences_vertexFibers_natural
    {A C : SSet.{u}} {p : A ⟶ S} {q : C ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q) :
    IsCartesianEquivalence f ↔ ∀ v : straighteningBasePoint.{u} ⟶ S,
      absoluteCartesianEquivalences (((Over.pullback (sharp.map v)).map f).left) := by
  apply ((cartesianEquivalence_tfae hp hq f).out 1 3).trans
  apply forall_congr'
  intro v
  let P := Over.pullback (sharp.map v)
  let e := naturalVertexFiberIso v p hp
  let d := naturalVertexFiberIso v q hq
  let k := e.hom ≫ P.map f ≫ d.inv
  have hk : k.left.hom = baseChangeMap (r := f.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w f)) v := by
    apply pullback.hom_ext
    · let bp := isPullback_naturalHom_of_isPullback (IsPullback.of_hasPullback p v) hp
      let bq := isPullback_naturalHom_of_isPullback (IsPullback.of_hasPullback q v) hq
      have hl : e.hom.left ≫ pullback.fst _ (sharp.map v) = naturalBaseChangeMap
          (IsPullback.of_hasPullback p v) hp := bp.isoPullback_hom_fst
      have hr : d.inv.left ≫ naturalBaseChangeMap (IsPullback.of_hasPullback q v) hq =
          pullback.fst _ (sharp.map v) := bq.isoPullback_inv_fst
      have hm : (P.map f).left ≫ pullback.fst _ (sharp.map v) =
          pullback.fst _ (sharp.map v) ≫ f.left := pullback.lift_fst _ _ _
      have h : k.left ≫ naturalBaseChangeMap (IsPullback.of_hasPullback q v) hq =
          naturalBaseChangeMap (IsPullback.of_hasPullback p v) hp ≫ f.left := by
        change (e.hom.left ≫ (P.map f).left ≫ d.inv.left) ≫ _ = _
        rw [Category.assoc, Category.assoc, hr, hm, ← Category.assoc, hl]
      exact (congrArg MarkedSSet.Hom.hom h).trans (pullback.lift_fst _ _ _).symm
    · exact (congrArg MarkedSSet.Hom.hom (Over.w k)).trans (pullback.lift_snd _ _ _).symm
  have hTest : IsCartesianEquivalence k ↔ SimplicialMap.IsCategoricalEquivalence k.left.hom := by
    apply ((cartesianEquivalence_tfae _ _ k).out 1 3).trans
    have h (w : straighteningBasePoint.{u} ⟶ straighteningBasePoint.{u}) :
        SimplicialMap.IsCategoricalEquivalence
          (baseChangeMap (r := k.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w k)) w) ↔
          SimplicialMap.IsCategoricalEquivalence k.left.hom := by
      let : IsIso w := isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ w
      have hp' := SimplicialMap.IsCategoricalEquivalence.of_isIso
        (pullback.fst (naturalVertexFiber v p hp).hom.hom w)
      have hq' := SimplicialMap.IsCategoricalEquivalence.of_isIso
        (pullback.fst (naturalVertexFiber v q hq).hom.hom w)
      have eq := baseChangeMap_fst (congrArg MarkedSSet.Hom.hom (Over.w k)) w
      exact ⟨fun h ↦ hp'.of_precomp (eq ▸ h.comp hq'),
        fun h ↦ hq'.of_postcomp (eq.symm ▸ hp'.comp h)⟩
    exact ⟨fun e ↦ (h (𝟙 _)).1 (e (𝟙 _)), fun e w ↦ (h w).2 e⟩
  rw [← hk, ← hTest, absoluteCartesianEquivalences_iff_overPoint]
  change cartesianEquivalences _ k ↔ cartesianEquivalences _ (P.map f)
  exact iff_of_square (cartesianEquivalences _)
    (isCartesianEquivalence_of_isIso e.hom) (isCartesianEquivalence_of_isIso d.hom)
    (by simp [k])

/-- The vertex test for fibrant marked objects uses the actual marked slice
pullback, including its induced map. -/
theorem cartesianEquivalence_iff_absoluteCartesianEquivalences_vertexFibers
    {X Y : MarkedSSetOver S} (hX : IsCartesianFibrant X) (hY : IsCartesianFibrant Y) (f : X ⟶ Y) :
    IsCartesianEquivalence f ↔ ∀ v : straighteningBasePoint.{u} ⟶ S,
      absoluteCartesianEquivalences (((Over.pullback (sharp.map v)).map f).left) := by
  obtain ⟨A, p, hp, ⟨e⟩⟩ := (isCartesianFibrant_iff_exists_iso_natural X).1 hX
  obtain ⟨C, q, hq, ⟨d⟩⟩ := (isCartesianFibrant_iff_exists_iso_natural Y).1 hY
  let k := e.inv ≫ f ≫ d.hom
  have hh : e.hom ≫ k = f ≫ d.hom := by simp [k]
  have hw := iff_of_square (cartesianEquivalences _)
    (isCartesianEquivalence_of_isIso e.hom) (isCartesianEquivalence_of_isIso d.hom) hh.symm
  refine hw.trans ((cartesianEquivalence_iff_absoluteCartesianEquivalences_vertexFibers_natural hp hq k).trans ?_)
  apply forall_congr'
  intro v
  let P := Over.pullback (sharp.map v) ⋙ Over.forget _
  exact iff_of_square absoluteCartesianEquivalences
    (absolute_mem_of_iso (P.map e.inv)) (absolute_mem_of_iso (P.map d.inv)) (by
      change P.map k ≫ P.map d.inv = P.map e.inv ≫ P.map f
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      simp [k])

/-- For the original marked right adjoint, the literal vertex tests are the
weak-equivalence tests of the original map on the corresponding labels. -/
theorem coherentMarkedUnstraightening_cartesianEquivalence_iff_vertexLabels
    [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    {F G : MarkedSimplicialPresheafDiagram B} (p : F ⟶ G)
    (hF : IsCartesianFibrant ((coherentMarkedUnstraighteningFunctor φ).obj F))
    (hG : IsCartesianFibrant ((coherentMarkedUnstraighteningFunctor φ).obj G))
    (hFV : ∀ b : B, IsFibrant (F.value b)) (hGV : ∀ b : B, IsFibrant (G.value b)) :
    IsCartesianEquivalence ((coherentMarkedUnstraighteningFunctor φ).map p) ↔
      ∀ v : straighteningBasePoint.{u} ⟶ S,
        absoluteCartesianEquivalences
          (component p ((coherentRealization.map v ≫ φ).obj straighteningPointObject)) := by
  refine (cartesianEquivalence_iff_absoluteCartesianEquivalences_vertexFibers hF hG _).trans ?_
  apply forall_congr'
  intro v
  let b := (coherentRealization.map v ≫ φ).obj straighteningPointObject
  let := hFV b
  let := hGV b
  exact (coherentMarkedUnstraighteningVertexFiber_cartesianEquivalences_iff v φ p).trans
    (markedPointUnstraightening_map_absoluteCartesianEquivalences_iff hC hW (component p b))

end

end HigherToposTheory
