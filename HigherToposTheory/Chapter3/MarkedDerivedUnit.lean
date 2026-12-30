module

import all HigherToposTheory.Chapter3.FiniteCartesianReplacement
import HigherToposTheory.Chapter1.PerfectModelRecognition
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import HigherToposTheory.Chapter3.MarkedSliceAdjunctions
import all HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
import all HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter3.MarkedOppositeMappingSpaces

import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint

import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber

import HigherToposTheory.Chapter3.MarkedPrismBaseChange
import HigherToposTheory.Chapter3.RelativeNerveFunctoriality

import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {S : SSet.{u}}

private def vertexFiber (X : MarkedSSetOver S) (s : (Δ[0] : SSet.{u}) ⟶ S) : MarkedSSet.{u} :=
  X.left.comap (pullback.fst X.hom.hom s)

private def vertexFiberFst (X : MarkedSSetOver S) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    vertexFiber X s ⟶ X.left :=
  comapHom _ _

private def vertexFiberSnd (X : MarkedSSetOver S) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    vertexFiber X s ⟶ sharp.obj (Δ[0] : SSet.{u}) :=
  (sharpHomEquiv _ _).symm (pullback.snd X.hom.hom s)

private theorem isPullback_vertexFiber (X : MarkedSSetOver S) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    IsPullback (vertexFiberFst X s) (vertexFiberSnd X s) X.hom (sharp.map s) :=
  isPullback_of_marked_iff (IsPullback.of_hasPullback X.hom.hom s)
    (fun _ ↦ ⟨fun h ↦ ⟨h, trivial⟩, And.left⟩)

private def vertexFiberMap {X Y : MarkedSSetOver S} (f : X ⟶ Y) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    vertexFiber X s ⟶ vertexFiber Y s where
  hom := baseChangeMap (congrArg Hom.hom (Over.w f)) s
  map_mem {e} he := by
    change (e ≫ _) ≫ pullback.fst Y.hom.hom s ∈ Y.left.marked
    rw [Category.assoc, baseChangeMap_fst, ← Category.assoc]
    exact f.left.map_mem he

private theorem vertexFiberMap_fst {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    vertexFiberMap f s ≫ vertexFiberFst Y s = vertexFiberFst X s ≫ f.left :=
  hom_ext (baseChangeMap_fst (congrArg Hom.hom (Over.w f)) s)

private theorem vertexFiberMap_snd {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    vertexFiberMap f s ≫ vertexFiberSnd Y s = vertexFiberSnd X s :=
  hom_ext (baseChangeMap_snd (congrArg Hom.hom (Over.w f)) s)

private def vertexFiberFunctor (s : (Δ[0] : SSet.{u}) ⟶ S) : MarkedSSetOver S ⥤ MarkedSSet.{u} where
  obj X := vertexFiber X s
  map f := vertexFiberMap f s
  map_id X := (isPullback_vertexFiber X s).hom_ext
    (by rw [vertexFiberMap_fst, Over.id_left, Category.comp_id, Category.id_comp])
    (by rw [vertexFiberMap_snd, Category.id_comp])
  map_comp {X Y Z} f g := (isPullback_vertexFiber Z s).hom_ext
    (by rw [vertexFiberMap_fst, Category.assoc, vertexFiberMap_fst, ← Category.assoc,
      vertexFiberMap_fst, Category.assoc, Over.comp_left])
    (by rw [vertexFiberMap_snd, Category.assoc, vertexFiberMap_snd, vertexFiberMap_snd])

private def oppositeVertex (s : (Δ[0] : SSet.{u}) ⟶ S) : (Δ[0] : SSet.{u}) ⟶ S.op :=
  (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map s

private theorem oppositeVertex_surjective : Function.Surjective (@oppositeVertex S) := by
  intro s
  obtain ⟨t, ht⟩ := SSet.opEquivalence.fullyFaithfulFunctor.map_surjective
    ((stdSimplex.opIso ⦋0⦌).hom ≫ s)
  refine ⟨t, ?_⟩
  change SSet.opFunctor.map t = _ at ht
  rw [oppositeVertex, ht, Iso.inv_hom_id_assoc]

private def oppositeSharpPointIso :
    oppositeFunctor.obj (sharp.obj (Δ[0] : SSet.{u})) ≅ sharp.obj (Δ[0] : SSet.{u}) :=
  sharpOppositeIso _ ≪≫ sharp.mapIso (stdSimplex.opIso ⦋0⦌)

private theorem isPullback_oppositeVertexFiber (X : MarkedSSetOver S)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    IsPullback (oppositeFunctor.map (vertexFiberFst X s))
      (oppositeFunctor.map (vertexFiberSnd X s) ≫ oppositeSharpPointIso.hom)
      ((oppositeOver S).obj X).hom (sharp.map (oppositeVertex s)) := by
  let : oppositeFunctor.{u}.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  apply ((isPullback_vertexFiber X s).map oppositeFunctor).of_iso'
    (Iso.refl _) (Iso.refl _) oppositeSharpPointIso.symm (sharpOppositeIso S).symm
  · simp
  · simp
  · rfl
  · apply hom_ext
    change (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map s =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map s ≫ 𝟙 S.op
    rw [Category.comp_id]

private def oppositeVertexFiberIso (X : MarkedSSetOver S) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    oppositeFunctor.obj (vertexFiber X s) ≅ vertexFiber ((oppositeOver S).obj X) (oppositeVertex s) :=
  (isPullback_oppositeVertexFiber X s).isoPullback ≪≫
    (isPullback_vertexFiber ((oppositeOver S).obj X) (oppositeVertex s)).isoPullback.symm

private theorem oppositeVertexFiberIso_hom_fst (X : MarkedSSetOver S)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    (oppositeVertexFiberIso X s).hom ≫ vertexFiberFst ((oppositeOver S).obj X) (oppositeVertex s) =
      oppositeFunctor.map (vertexFiberFst X s) := by
  let h := isPullback_vertexFiber ((oppositeOver S).obj X) (oppositeVertex s)
  let k := isPullback_oppositeVertexFiber X s
  have he : h.isoPullback.inv ≫ vertexFiberFst ((oppositeOver S).obj X)
      (oppositeVertex s) = pullback.fst _ _ := by
    exact (congrArg (h.isoPullback.inv ≫ ·) h.isoPullback_hom_fst.symm).trans
      (h.isoPullback.inv_hom_id_assoc _)
  change (k.isoPullback.hom ≫ h.isoPullback.inv) ≫
    vertexFiberFst ((oppositeOver S).obj X) (oppositeVertex s) = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (k.isoPullback.hom ≫ ·) he).trans k.isoPullback_hom_fst)

private theorem oppositeVertexFiberIso_hom_snd (X : MarkedSSetOver S)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    (oppositeVertexFiberIso X s).hom ≫ vertexFiberSnd ((oppositeOver S).obj X) (oppositeVertex s) =
      oppositeFunctor.map (vertexFiberSnd X s) ≫ oppositeSharpPointIso.hom := by
  let h := isPullback_vertexFiber ((oppositeOver S).obj X) (oppositeVertex s)
  let k := isPullback_oppositeVertexFiber X s
  have he : h.isoPullback.inv ≫ vertexFiberSnd ((oppositeOver S).obj X)
      (oppositeVertex s) = pullback.snd _ _ := by
    exact (congrArg (h.isoPullback.inv ≫ ·) h.isoPullback_hom_snd.symm).trans
      (h.isoPullback.inv_hom_id_assoc _)
  change (k.isoPullback.hom ≫ h.isoPullback.inv) ≫
    vertexFiberSnd ((oppositeOver S).obj X) (oppositeVertex s) = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (k.isoPullback.hom ≫ ·) he).trans k.isoPullback_hom_snd)

private theorem oppositeVertexFiberIso_naturality {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    oppositeFunctor.map (vertexFiberMap f s) ≫ (oppositeVertexFiberIso Y s).hom =
      (oppositeVertexFiberIso X s).hom ≫ vertexFiberMap ((oppositeOver S).map f) (oppositeVertex s) := by
  apply (isPullback_vertexFiber ((oppositeOver S).obj Y) (oppositeVertex s)).hom_ext
  · rw [Category.assoc, oppositeVertexFiberIso_hom_fst, Category.assoc, vertexFiberMap_fst,
      ← Category.assoc, oppositeVertexFiberIso_hom_fst]
    change oppositeFunctor.map _ ≫ oppositeFunctor.map _ =
      oppositeFunctor.map _ ≫ oppositeFunctor.map _
    rw [← Functor.map_comp, ← Functor.map_comp, vertexFiberMap_fst]
  · rw [Category.assoc, oppositeVertexFiberIso_hom_snd, Category.assoc, vertexFiberMap_snd,
      oppositeVertexFiberIso_hom_snd, ← Functor.map_comp_assoc, vertexFiberMap_snd]

private theorem absoluteCartesianEquivalences_opposite_iff {A B : MarkedSSet.{u}} (f : A ⟶ B) :
    absoluteCartesianEquivalences (oppositeFunctor.map f) ↔ absoluteCartesianEquivalences f := by
  refine ⟨absoluteCartesianEquivalences_of_opposite f, fun hf ↦ ?_⟩
  apply absoluteCartesianEquivalences_of_opposite
  let W := absoluteCartesianEquivalences
  let e := oppositeFunctorCompIso.{u}
  have hA : W (e.hom.app A) := isCartesianEquivalence_of_isIso (overPointFunctor.map _)
  have hB : W (e.hom.app B) := isCartesianEquivalence_of_isIso (overPointFunctor.map _)
  have h := e.hom.naturality f
  change oppositeFunctor.map (oppositeFunctor.map f) ≫ e.hom.app B = e.hom.app A ≫ f at h
  exact W.of_postcomp _ _ hB (h.symm ▸ W.comp_mem _ _ hA hf)

private theorem absoluteCartesianEquivalences_oppositeVertexFiber_iff
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    absoluteCartesianEquivalences (vertexFiberMap ((oppositeOver S).map f) (oppositeVertex s)) ↔
      absoluteCartesianEquivalences (vertexFiberMap f s) := by
  let W := absoluteCartesianEquivalences
  have hop := absoluteCartesianEquivalences_opposite_iff (vertexFiberMap f s)
  refine Iff.trans ?_ hop
  let eX := (oppositeVertexFiberIso X s).hom
  let eY := (oppositeVertexFiberIso Y s).hom
  have hX : W eX := isCartesianEquivalence_of_isIso (overPointFunctor.map _)
  have hY : W eY := isCartesianEquivalence_of_isIso (overPointFunctor.map _)
  have h := oppositeVertexFiberIso_naturality f s
  exact ⟨fun hf ↦ W.of_postcomp _ _ hY (h.symm ▸ W.comp_mem _ _ hX hf),
    fun hf ↦ W.of_precomp _ _ hX (h ▸ W.comp_mem _ _ hf hY)⟩

private theorem cartesianEquivalence_naturalPoint_of_categoricalEquivalence
    {A B : SSet.{u}} {p : A ⟶ (Δ[0] : SSet.{u})} {q : B ⟶ (Δ[0] : SSet.{u})}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (hf : SimplicialMap.IsCategoricalEquivalence f.left.hom) :
    IsCartesianEquivalence f := by
  apply ((cartesianEquivalence_tfae hp hq f).out 3 1).1
  intro s
  have hs : s = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  subst s
  let W := SSet.categoricalEquivalences
  let w : f.left.hom ≫ q = p := congrArg Hom.hom (Over.w f)
  let s := 𝟙 (Δ[0] : SSet.{u})
  have h := baseChangeMap_fst w s
  have hf' := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hf
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  change W (baseChangeMap w s)
  exact W.of_postcomp _ _ (W.of_isIso (pullback.fst q s))
    (h.symm ▸ W.comp_mem _ _ (W.of_isIso (pullback.fst p s)) hf')

private theorem absoluteCartesianEquivalences_naturalPoint_iff
    {A B : SSet.{u}} {p : A ⟶ (Δ[0] : SSet.{u})} {q : B ⟶ (Δ[0] : SSet.{u})}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q) :
    absoluteCartesianEquivalences f.left ↔ SimplicialMap.IsCategoricalEquivalence f.left.hom := by
  refine ⟨categoricalEquivalences_of_absolute_naturalPoint hp hq f, fun hf ↦ ?_⟩
  let eA : overPointFunctor.obj (natural p hp) ≅ MarkedSSetOver.mk (natural p hp) p :=
    Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  let eB : overPointFunctor.obj (natural q hq) ≅ MarkedSSetOver.mk (natural q hq) q :=
    Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  have comm : overPointFunctor.map f.left ≫ eB.hom = eA.hom ≫ f :=
    Over.OverMorphism.ext (by change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left; rw [Category.comp_id, Category.id_comp])
  let W := cartesianEquivalences (Δ[0] : SSet.{u})
  exact W.of_postcomp _ _ (isCartesianEquivalence_of_isIso eB.hom)
    (comm.symm ▸ W.comp_mem _ _ (isCartesianEquivalence_of_isIso eA.hom)
      (cartesianEquivalence_naturalPoint_of_categoricalEquivalence hp hq f hf))

private def vertexFiberNaturallyMarkedIso {A : SSet.{u}} {p : A ⟶ S}
    (hp : IsCartesianFibration p) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    vertexFiber (MarkedSSetOver.mk (natural p hp) p) s ≅
      natural (pullback.snd p s) (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p s) hp) where
  hom :=
    { hom := 𝟙 _
      map_mem := fun {e} h ↦ by
        rw [Category.comp_id]
        exact (mem_natural_baseChange_iff (IsPullback.of_hasPullback p s) hp e).2 h }
  inv :=
    { hom := 𝟙 _
      map_mem := fun {e} h ↦ by
        have hg := (mem_natural_baseChange_iff (IsPullback.of_hasPullback p s) hp e).1 h
        change (e ≫ 𝟙 _) ≫ pullback.fst p s ∈ (natural p hp).marked
        rw [Category.comp_id]
        exact hg }
  hom_inv_id := hom_ext (Category.id_comp _)
  inv_hom_id := hom_ext (Category.id_comp _)

private theorem absoluteCartesianEquivalences_vertexFiberMap_iff {A B : SSet.{u}}
    {p : A ⟶ S} {q : B ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    absoluteCartesianEquivalences (vertexFiberMap f s) ↔
      SimplicialMap.IsCategoricalEquivalence (vertexFiberMap f s).hom := by
  let eA := vertexFiberNaturallyMarkedIso hp s
  let eB := vertexFiberNaturallyMarkedIso hq s
  let g := vertexFiberMap f s
  let hP := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p s) hp
  let hQ := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q s) hq
  let g' : MarkedSSetOver.mk (natural (pullback.snd p s) hP) (pullback.snd p s) ⟶
      MarkedSSetOver.mk (natural (pullback.snd q s) hQ) (pullback.snd q s) :=
    Over.homMk (eA.inv ≫ g ≫ eB.hom) (isTerminalSharpPoint.hom_ext _ _)
  have hg : g'.left.hom = g.hom := by
    change 𝟙 _ ≫ g.hom ≫ 𝟙 _ = g.hom
    rw [Category.id_comp, Category.comp_id]
  rw [← hg, ← absoluteCartesianEquivalences_naturalPoint_iff hP hQ g']
  let W := absoluteCartesianEquivalences
  have hA : W eA.inv := isCartesianEquivalence_of_isIso (overPointFunctor.map eA.inv)
  have hB : W eB.hom := isCartesianEquivalence_of_isIso (overPointFunctor.map eB.hom)
  change W g ↔ W (eA.inv ≫ g ≫ eB.hom)
  exact ⟨fun h ↦ W.comp_mem _ _ hA (W.comp_mem _ _ h hB),
    fun h ↦ W.of_postcomp _ _ hB (W.of_precomp _ _ hA h)⟩

private theorem cartesianEquivalence_iff_vertexFibers_of_natural {A B : SSet.{u}}
    {p : A ⟶ S} {q : B ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q) :
    IsCartesianEquivalence f ↔ ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      absoluteCartesianEquivalences (vertexFiberMap f s) :=
  ((cartesianEquivalence_tfae hp hq f).out 1 3).trans
    ⟨fun h s ↦ (absoluteCartesianEquivalences_vertexFiberMap_iff hp hq f s).2 (h s),
      fun h s ↦ (absoluteCartesianEquivalences_vertexFiberMap_iff hp hq f s).1 (h s)⟩

private theorem cartesianEquivalence_iff_vertexFibers {X Y : MarkedSSetOver S}
    (hX : markedAnodyne.rlp X.hom) (hY : markedAnodyne.rlp Y.hom) (f : X ⟶ Y) :
    IsCartesianEquivalence f ↔ ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      absoluteCartesianEquivalences (vertexFiberMap f s) := by
  obtain ⟨hp, hmX⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural X.left X.hom.hom).1 hX
  obtain ⟨hq, hmY⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural Y.left Y.hom.hom).1 hY
  let X' := MarkedSSetOver.mk (natural X.hom.hom hp) X.hom.hom
  let Y' := MarkedSSetOver.mk (natural Y.hom.hom hq) Y.hom.hom
  let markIso (Z : MarkedSSetOver S) (h : IsCartesianFibration Z.hom.hom)
      (hm : Z.left = natural Z.hom.hom h) :
      Z ≅ MarkedSSetOver.mk (natural Z.hom.hom h) Z.hom.hom :=
    Over.isoMk (eqToIso hm) (by
      apply hom_ext
      have hu : (eqToHom hm).hom = 𝟙 Z.left.obj := by
        change forget.map (eqToHom hm) = _
        rw [eqToHom_map]
        rfl
      change (eqToHom hm).hom ≫ Z.hom.hom = Z.hom.hom
      exact (congrArg (· ≫ Z.hom.hom) hu).trans (Category.id_comp _))
  let eX := markIso X hp hmX
  let eY := markIso Y hq hmY
  let g : X' ⟶ Y' := eX.inv ≫ f ≫ eY.hom
  let W := cartesianEquivalences S
  let V := absoluteCartesianEquivalences
  have hX' : W eX.inv := isCartesianEquivalence_of_isIso eX.inv
  have hY' : W eY.hom := isCartesianEquivalence_of_isIso eY.hom
  have h₁ : W f ↔ W g :=
    ⟨fun h ↦ W.comp_mem _ _ hX' (W.comp_mem _ _ h hY'),
      fun h ↦ W.of_postcomp _ _ hY' (W.of_precomp _ _ hX' h)⟩
  have h₂ (s : (Δ[0] : SSet.{u}) ⟶ S) : V (vertexFiberMap f s) ↔ V (vertexFiberMap g s) := by
    let F := vertexFiberFunctor s
    let e₁ := F.map eX.inv
    let e₂ := F.map eY.hom
    have he₁ : V e₁ := isCartesianEquivalence_of_isIso (overPointFunctor.map e₁)
    have he₂ : V e₂ := isCartesianEquivalence_of_isIso (overPointFunctor.map e₂)
    change V (F.map f) ↔ V (F.map (eX.inv ≫ f ≫ eY.hom))
    rw [Functor.map_comp, Functor.map_comp]
    exact ⟨fun h ↦ V.comp_mem _ _ he₁ (V.comp_mem _ _ h he₂),
      fun h ↦ V.of_postcomp _ _ he₂ (V.of_precomp _ _ he₁ h)⟩
  exact h₁.trans ((cartesianEquivalence_iff_vertexFibers_of_natural hp hq g).trans
    ⟨fun h s ↦ (h₂ s).2 (h s), fun h s ↦ (h₂ s).1 (h s)⟩)

private theorem isCartesianEquivalence_oppositeOver_iff_vertexFibers {X Y : MarkedSSetOver S}
    (hX : markedAnodyne.rlp (oppositeFunctor.map X.hom))
    (hY : markedAnodyne.rlp (oppositeFunctor.map Y.hom)) (f : X ⟶ Y) :
    IsCartesianEquivalence ((oppositeOver S).map f) ↔ ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      absoluteCartesianEquivalences (vertexFiberMap f s) := by
  have h (Z : MarkedSSetOver S) (hZ : markedAnodyne.rlp (oppositeFunctor.map Z.hom)) :
      markedAnodyne.rlp ((oppositeOver S).obj Z).hom :=
    (markedAnodyne.rlp.cancel_right_of_respectsIso _ (sharpOppositeIso S).hom).2 hZ
  exact (cartesianEquivalence_iff_vertexFibers (h X hX) (h Y hY) _).trans
    ⟨fun hf s ↦ (absoluteCartesianEquivalences_oppositeVertexFiber_iff f s).1 (hf _),
      fun hf s ↦ by
        obtain ⟨t, rfl⟩ := oppositeVertex_surjective s
        exact (absoluteCartesianEquivalences_oppositeVertexFiber_iff f t).2 (hf t)⟩

/-- Cartesian equivalence between two objects satisfying the marked Cartesian
lifting tests is detected by the underlying maps of their actual strict fibers. -/
theorem cartesianEquivalence_iff_underlying_vertexFibers {X Y : MarkedSSetOver S}
    (hX : markedAnodyne.rlp X.hom) (hY : markedAnodyne.rlp Y.hom) (f : X ⟶ Y) :
    IsCartesianEquivalence f ↔ ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      SSet.categoricalEquivalences
        (baseChangeMap (r := f.left.hom) (congrArg Hom.hom (Over.w f)) s) := by
  obtain ⟨hp, hmX⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural X.left X.hom.hom).1 hX
  obtain ⟨hq, hmY⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural Y.left Y.hom.hom).1 hY
  let X' := MarkedSSetOver.mk (natural X.hom.hom hp) X.hom.hom
  let Y' := MarkedSSetOver.mk (natural Y.hom.hom hq) Y.hom.hom
  let naturalIso (Z : MarkedSSetOver S) (h : IsCartesianFibration Z.hom.hom)
      (hm : Z.left = natural Z.hom.hom h) :
      Z ≅ MarkedSSetOver.mk (natural Z.hom.hom h) Z.hom.hom :=
    Over.isoMk (eqToIso hm) (by
      apply hom_ext
      have hu : (eqToHom hm).hom = 𝟙 Z.left.obj := by
        change forget.map (eqToHom hm) = _
        rw [eqToHom_map]
        rfl
      change (eqToHom hm).hom ≫ Z.hom.hom = Z.hom.hom
      exact (congrArg (· ≫ Z.hom.hom) hu).trans (Category.id_comp _))
  let eX := naturalIso X hp hmX
  let eY := naturalIso Y hq hmY
  let g : X' ⟶ Y' := eX.inv ≫ f ≫ eY.hom
  let W := cartesianEquivalences S
  have hX' : W eX.inv := isCartesianEquivalence_of_isIso eX.inv
  have hY' : W eY.hom := isCartesianEquivalence_of_isIso eY.hom
  have h₁ : W f ↔ W g :=
    ⟨fun h ↦ W.comp_mem _ _ hX' (W.comp_mem _ _ h hY'),
      fun h ↦ W.of_postcomp _ _ hY' (W.of_precomp _ _ hX' h)⟩
  refine h₁.trans (((cartesianEquivalence_tfae hp hq g).out 1 3).trans ?_)
  let V := SSet.categoricalEquivalences
  have h₂ (s : (Δ[0] : SSet.{u}) ⟶ S) :
      V (vertexFiberMap f s).hom ↔ V (vertexFiberMap g s).hom := by
    let F := vertexFiberFunctor s ⋙ forget
    let e₁ := F.map eX.inv
    let e₂ := F.map eY.hom
    have he₁ : V e₁ := V.of_isIso e₁
    have he₂ : V e₂ := V.of_isIso e₂
    change V (F.map f) ↔ V (F.map (eX.inv ≫ f ≫ eY.hom))
    rw [Functor.map_comp, Functor.map_comp]
    exact ⟨fun h ↦ V.comp_mem _ _ he₁ (V.comp_mem _ _ h he₂),
      fun h ↦ V.of_postcomp _ _ he₂ (V.of_precomp _ _ he₁ h)⟩
  exact ⟨fun h s ↦ (h₂ s).2
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 (h s)),
    fun h s ↦ (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      ((h₂ s).1 (h s))⟩

/-- The exact finite replacement detects the Cartesian weak class by the
original strict simplicial fibers over every vertex of the fixed base. -/
theorem cartesianEquivalence_iff_finiteCartesianReplacement_vertexFibers
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    IsCartesianEquivalence f ↔ ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      SSet.categoricalEquivalences
        (baseChangeMap (r := ((finiteCartesianReplacement S).map f).left.hom)
          (congrArg Hom.hom (Over.w ((finiteCartesianReplacement S).map f))) s) := by
  let T := finiteCartesianReplacement S
  let i := finiteCartesianReplacementUnit S
  let W := cartesianEquivalences S
  have hu (Z : MarkedSSetOver S) : W (i.app Z) :=
    (cartesianEquivalences_cofibrations_finiteCartesianReplacementUnit S Z).1
  have hR (Z : MarkedSSetOver S) : markedAnodyne.rlp (T.obj Z).hom :=
    (rlp_markedAnodyne_toSharp_iff_eq_natural _ _).2
      (finiteCartesianReplacement_exists_eq_natural S Z)
  have hn : f ≫ i.app Y = i.app X ≫ T.map f := i.naturality f
  have hf : W f ↔ W (T.map f) :=
    ⟨fun h ↦ W.of_precomp _ _ (hu X) (hn ▸ W.comp_mem _ _ h (hu Y)),
      fun h ↦ W.of_postcomp _ _ (hu Y) (hn.symm ▸ W.comp_mem _ _ (hu X) h)⟩
  exact hf.trans (cartesianEquivalence_iff_underlying_vertexFibers (hR X) (hR Y) (T.map f))

/-- Take the underlying actual strict fiber after the finite Cartesian
replacement. This functor preserves filtered colimits. -/
def finiteReplacementVertexFiber (s : (Δ[0] : SSet.{u}) ⟶ S) :
    MarkedSSetOver S ⥤ SSet.{u} :=
  finiteCartesianReplacement S ⋙ forgetOver S ⋙ Over.pullback s ⋙ Over.forget _

/-- The comparison used to detect the Cartesian weak class is an actual
filtered-colimit-preserving composite of functors. -/
theorem preservesColimitsOfShape_finiteReplacementVertexFiber
    (s : (Δ[0] : SSet.{u}) ⟶ S) {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J] :
    PreservesColimitsOfShape J (finiteReplacementVertexFiber s) := by
  let : PreservesColimitsOfShape J (finiteCartesianReplacement S) :=
    preservesColimitsOfShape_finiteCartesianReplacement S
  let : (forgetOver S).IsLeftAdjoint := (sharpOverAdjunction S).isLeftAdjoint
  let : (Over.pullback s).IsLeftAdjoint :=
    LeanFormalizations.Quasicategories.simplicialSlicePullback_isLeftAdjoint s
  dsimp only [finiteReplacementVertexFiber]
  infer_instance

/-- A Cartesian equivalence is detected by the categorical equivalences
obtained from the actual strict-fiber functors after finite replacement. -/
theorem cartesianEquivalence_iff_finiteReplacementVertexFiber
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    IsCartesianEquivalence f ↔ ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      SSet.categoricalEquivalences ((finiteReplacementVertexFiber s).map f) :=
  cartesianEquivalence_iff_finiteCartesianReplacement_vertexFibers f


end

end HigherToposTheory.MarkedSSet

namespace HigherToposTheory.RelativeNerve

noncomputable section

open MarkedSSet

variable {C : Type u} [SmallCategory C]

set_option backward.isDefEq.respectTransparency false

local notation "U" => MarkedSSet.forgetOver (nerve C)
local notation "L" => markedLeftAdjointFunctor (C := C)
local notation "N" => markedRelativeNerveFunctor (C := C)

/-- The original strict fiber with the marking pulled back from the total space. -/
def markedStrictFiber (X : MarkedSSetOver (nerve C)) (c : C) : MarkedSSet.{u} :=
  X.left.comap (pullback.fst ((U).obj X).hom (nervePoint c))

/-- Include the original marked strict fiber into the left-adjoint value. -/
def markedStrictFiberToLeftAdjointValue (X : MarkedSSetOver (nerve C)) (c : C) :
    markedStrictFiber X c ⟶ markedLeftAdjointValue X c where
  hom := strictFiberToLeftAdjointValue ((U).obj X) c
  map_mem {e} he := by
    change (e ≫ strictFiberToLeftAdjointValue ((U).obj X) c) ≫
      leftAdjointValueToInput ((U).obj X) c ∈ X.left.marked
    rwa [Category.assoc, strictFiberToLeftAdjointValue_toInput]

set_option maxHeartbeats 900000 in
/-- When the opposite projection satisfies the marked Cartesian lifting tests,
the inclusion given by the terminal identity is marked anodyne. -/
theorem markedAnodyne_markedStrictFiberToLeftAdjointValue
    (X : MarkedSSetOver (nerve C)) (c : C)
    (hX : markedAnodyne.rlp (oppositeFunctor.map X.hom)) :
    markedAnodyne (markedStrictFiberToLeftAdjointValue X c) := by
  let V := markedLeftAdjointValue X c
  let Z := markedStrictFiber X c
  let p := X.hom
  let b := sharp.map (nerveMap (Over.forget c))
  let j := sharp.map (terminalIdentity c)
  let a : V ⟶ X.left := comapHom X.left (leftAdjointValueToInput ((U).obj X) c)
  let v : V ⟶ sharp.obj (nerve (Over c)) :=
    (sharpHomEquiv V _).symm (leftAdjointValueToOverNerve ((U).obj X) c)
  let i := markedStrictFiberToLeftAdjointValue X c
  let u : Z ⟶ sharp.obj (Δ[0] : SSet.{u}) :=
    (sharpHomEquiv Z _).symm (pullback.snd ((U).obj X).hom (nervePoint c))
  have hV : IsPullback v a b p :=
    MarkedSSet.isPullback_of_marked_iff (isPullback_leftAdjointValue ((U).obj X) c).flip
    (fun _ ↦ ⟨fun h ↦ ⟨trivial, h⟩, And.right⟩)
  have hInput : (i ≫ a).hom = pullback.fst ((U).obj X).hom (nervePoint c) :=
    strictFiberToLeftAdjointValue_toInput ((U).obj X) c
  have hPoint : i ≫ v = u ≫ j := MarkedSSet.hom_ext
    (strictFiberToLeftAdjointValue_toOverNerve ((U).obj X) c)
  have hZ : IsPullback u (i ≫ a) (j ≫ b) p := by
    apply MarkedSSet.isPullback_of_marked_iff
    · change IsPullback (pullback.snd _ (nervePoint c)) (i ≫ a).hom
        (terminalIdentity c ≫ nerveMap (Over.forget c)) ((U).obj X).hom
      rw [hInput, terminalIdentity_forget]
      exact (IsPullback.of_hasPullback ((U).obj X).hom (nervePoint c)).flip
    · intro e
      rw [hInput]
      exact ⟨fun h ↦ ⟨trivial, h⟩, And.right⟩
  have hJ : rightAnodyneExtensions (terminalIdentity c) := by
    have ht : IsFinal (nerve (Over c)) (nerveEquiv.symm (Over.mk (𝟙 c))) :=
      (isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨Over.mkIdTerminal⟩
    exact ht.rightAnodyneExtensions_point
  let k := (baseChangeTotal p).map (Over.homMk j : Over.mk (j ≫ b) ⟶ Over.mk b)
  have hk : markedAnodyne k :=
    markedAnodyne_baseChangeTotal_sharp_rightAnodyne p hX hJ b
  have hcomp : i ≫ hV.isoPullback.hom = hZ.isoPullback.hom ≫ k := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, hPoint]
      have h : k ≫ pullback.fst b p = pullback.fst (j ≫ b) p ≫ j := pullback.lift_fst _ _ _
      rw [Category.assoc, h, ← Category.assoc, IsPullback.isoPullback_hom_fst]
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd]
      have h : k ≫ pullback.snd b p = pullback.snd (j ≫ b) p := pullback.lift_snd _ _ _
      rw [Category.assoc, h, IsPullback.isoPullback_hom_snd]
  apply (markedAnodyne.cancel_right_of_respectsIso i hV.isoPullback.hom).1
  rw [hcomp]
  exact markedAnodyne.comp_mem _ _ (markedAnodyne.of_isIso _) hk


/-- Including a diagram value into the original marked relative nerve preserves
exactly the markings of that value. -/
def markedValueToRelativeNerve (F : C ⥤ MarkedSSet.{u}) (c : C) :
    F.obj c ⟶ (markedRelativeNerveFunctor.obj F).left where
  hom := relativeNerveFiberInclusion (F ⋙ forget) c
  map_mem {e} he := (markedRelativeNerve_fiberInclusion_mem_iff F c e).2 he

private theorem unitMap_onStrictFiber (X : Over (nerve C)) (c : C) :
    pullback.fst X.hom (nervePoint c) ≫ unitMap X =
      strictFiberToLeftAdjointValue X c ≫ relativeNerveFiberInclusion (leftAdjointObj X) c := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  let y := (pullback.fst X.hom (nervePoint c)).app d x
  let σ : ComposableArrows C d.unop.len := (Functor.const _).obj c
  have hy : X.hom.app d y = σ :=
    congrArg (fun k : pullback X.hom (nervePoint c) ⟶ nerve C ↦ k.app d x) pullback.condition
  change unitSimplex X y (X.hom.app d y) rfl =
    constantBaseSimplex (leftAdjointObj X) c d.unop ((strictFiberToLeftAdjointValue X c).app d x)
  rw [unitSimplex_congr X y rfl hy hy]
  let F := leftAdjointObj X
  let t := unitSimplex X y σ hy
  have ht : t.base = (Functor.const _).obj c := rfl
  refine (constantBaseSimplex_unique F c d.unop t ht).trans ?_
  change constantBaseSimplex F c d.unop
    (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (prefixGenerator X y σ hy (Fin.last d.unop.len)) ≫
      F.map (𝟙 c))) = _
  rw [F.map_id, Category.comp_id, Equiv.apply_symm_apply]
  congr 1
  exact (prefixGenerator_last X y σ hy).trans (strictFiberToLeftAdjointValue_app X c d x).symm

set_option maxHeartbeats 750000 in
/-- The actual marked adjunction mate on the strict fiber first includes that
fiber into the value of the marked left adjoint and then applies the given component. -/
theorem markedAdjunction_mate_onStrictFiber (X : MarkedSSetOver (nerve C))
    (F : C ⥤ MarkedSSet.{u}) (a : (L).obj X ⟶ F) (c : C) :
    comapHom X.left (pullback.fst ((U).obj X).hom (nervePoint c)) ≫
        ((markedAdjunction.homEquiv X F) a).left =
      markedStrictFiberToLeftAdjointValue X c ≫ a.app c ≫ markedValueToRelativeNerve F c := by
  rw [Adjunction.homEquiv_unit]
  apply MarkedSSet.hom_ext
  let a₀ := Functor.whiskerRight a forget
  change pullback.fst ((U).obj X).hom (nervePoint c) ≫
        (unitMap ((U).obj X) ≫ relativeNerveMap a₀) =
      strictFiberToLeftAdjointValue ((U).obj X) c ≫ a₀.app c ≫
        relativeNerveFiberInclusion (F ⋙ forget) c
  rw [← Category.assoc, unitMap_onStrictFiber, Category.assoc,
    ← relativeNerveFiberInclusion_naturality]

/-- The induced map on original strict fibers with their induced markings. -/
def markedStrictFiberMap {X Y : MarkedSSetOver (nerve C)} (f : X ⟶ Y) (c : C) :
    markedStrictFiber X c ⟶ markedStrictFiber Y c where
  hom := baseChangeMap (congrArg Hom.hom (Over.w f)) (nervePoint c)
  map_mem {e} he := by
    have hf : baseChangeMap (congrArg Hom.hom (Over.w f)) (nervePoint c) ≫
        pullback.fst ((U).obj Y).hom (nervePoint c) =
      pullback.fst ((U).obj X).hom (nervePoint c) ≫ f.left.hom :=
      baseChangeMap_fst _ _
    have hcomp : (e ≫ baseChangeMap (congrArg Hom.hom (Over.w f)) (nervePoint c)) ≫
        pullback.fst ((U).obj Y).hom (nervePoint c) =
      (e ≫ pullback.fst ((U).obj X).hom (nervePoint c)) ≫ f.left.hom :=
      (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) hf).trans (Category.assoc _ _ _).symm)
    change (e ≫ baseChangeMap (congrArg Hom.hom (Over.w f)) (nervePoint c)) ≫
      pullback.fst ((U).obj Y).hom (nervePoint c) ∈ Y.left.marked
    exact hcomp.symm ▸ f.left.map_mem he

/-- The original relative-nerve value identifies with the marked strict fiber. -/
def relativeNerveMarkedStrictFiberIso (F : C ⥤ MarkedSSet.{u}) (c : C) :
    markedStrictFiber ((N).obj F) c ≅ F.obj c := by
  let j := markedValueToRelativeNerve F c
  let h := isPullback_relativeNerveFiber (F ⋙ forget) c
  let e := (relativeNerveFiberIso (F ⋙ forget) c).symm
  have hj : e.hom ≫ pullback.fst ((U).obj ((N).obj F)).hom (nervePoint c) = j.hom :=
    h.isoPullback_hom_fst
  refine (show F.obj c ≅ markedStrictFiber ((N).obj F) c from
    { hom := ⟨e.hom, ?_⟩
      inv := ⟨e.inv, ?_⟩
      hom_inv_id := MarkedSSet.hom_ext e.hom_inv_id
      inv_hom_id := MarkedSSet.hom_ext e.inv_hom_id }).symm
  · intro a ha
    change (a ≫ e.hom) ≫ pullback.fst ((U).obj ((N).obj F)).hom (nervePoint c) ∈ ((N).obj F).left.marked
    rw [Category.assoc, hj]
    exact j.map_mem ha
  · intro a ha
    apply (markedRelativeNerve_fiberInclusion_mem_iff F c _).1
    change (a ≫ e.inv) ≫ j.hom ∈ _
    rw [← hj, Category.assoc a e.inv, e.inv_hom_id_assoc]
    exact ha

private theorem relativeNerveMarkedStrictFiberIso_hom_toRelativeNerve
    (F : C ⥤ MarkedSSet.{u}) (c : C) :
    (relativeNerveMarkedStrictFiberIso F c).hom ≫ markedValueToRelativeNerve F c =
      comapHom _ (pullback.fst ((U).obj ((N).obj F)).hom (nervePoint c)) := by
  apply MarkedSSet.hom_ext
  let e := relativeNerveFiberIso (F ⋙ forget) c
  change e.hom ≫ relativeNerveFiberInclusion (F ⋙ forget) c = _
  rw [← (isPullback_relativeNerveFiber (F ⋙ forget) c).isoPullback_hom_fst]
  exact e.hom_inv_id_assoc _

/-- The marked strict fiber of the exact mate is the component preceded by
the canonical strict-fiber inclusion into the left-adjoint value. -/
theorem markedStrictFiberMap_mate (X : MarkedSSetOver (nerve C))
    (F : C ⥤ MarkedSSet.{u}) (a : (L).obj X ⟶ F) (c : C) :
    markedStrictFiberMap ((markedAdjunction.homEquiv X F) a) c ≫
      (relativeNerveMarkedStrictFiberIso F c).hom =
        markedStrictFiberToLeftAdjointValue X c ≫ a.app c := by
  let f := (markedAdjunction.homEquiv X F) a
  let j := markedValueToRelativeNerve F c
  apply MarkedSSet.hom_ext
  apply (isPullback_relativeNerveFiber (F ⋙ forget) c).hom_ext
  swap
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  change ((markedStrictFiberMap f c).hom ≫ (relativeNerveMarkedStrictFiberIso F c).hom.hom) ≫
      j.hom = ((markedStrictFiberToLeftAdjointValue X c).hom ≫ (a.app c).hom) ≫ j.hom
  let hj := congrArg Hom.hom (relativeNerveMarkedStrictFiberIso_hom_toRelativeNerve F c)
  change (relativeNerveMarkedStrictFiberIso F c).hom.hom ≫ j.hom =
    pullback.fst ((U).obj ((N).obj F)).hom (nervePoint c) at hj
  have hm := congrArg Hom.hom (markedAdjunction_mate_onStrictFiber X F a c)
  change pullback.fst ((U).obj X).hom (nervePoint c) ≫ f.left.hom =
    (markedStrictFiberToLeftAdjointValue X c).hom ≫ (a.app c).hom ≫ j.hom at hm
  rw [Category.assoc, hj, Category.assoc, ← hm]
  change baseChangeMap (congrArg Hom.hom (Over.w f)) (nervePoint c) ≫
    pullback.fst ((U).obj ((N).obj F)).hom (nervePoint c) = _
  exact baseChangeMap_fst _ _

/-- For an input satisfying the marked coCartesian lifting tests, the original
mate is an absolute marked equivalence on a strict fiber precisely when the given
component is an absolute marked equivalence. -/
theorem absoluteCartesianEquivalences_markedStrictFiberMap_mate_iff
    (X : MarkedSSetOver (nerve C)) (hX : markedAnodyne.rlp (oppositeFunctor.map X.hom))
    (F : C ⥤ MarkedSSet.{u}) (a : (L).obj X ⟶ F) (c : C) :
    absoluteCartesianEquivalences (markedStrictFiberMap ((markedAdjunction.homEquiv X F) a) c) ↔
      absoluteCartesianEquivalences (a.app c) := by
  let W := absoluteCartesianEquivalences
  let f := markedStrictFiberMap ((markedAdjunction.homEquiv X F) a) c
  let e := (relativeNerveMarkedStrictFiberIso F c).hom
  let i := markedStrictFiberToLeftAdjointValue X c
  have hi : W i := absoluteCartesianEquivalences_of_markedAnodyne _
    (markedAnodyne_markedStrictFiberToLeftAdjointValue X c hX)
  have he : W e := isCartesianEquivalence_of_isIso (overPointFunctor.map e)
  have h := markedStrictFiberMap_mate X F a c
  change W f ↔ W (a.app c)
  exact ⟨fun hf ↦ W.of_precomp i _ hi (h ▸ W.comp_mem f e hf he),
    fun ha ↦ W.of_postcomp f e he (h.symm ▸ W.comp_mem i _ hi ha)⟩

/-- For coCartesian fibrant input and an objectwise fibrant marked diagram,
the original adjunction mate is a coCartesian equivalence exactly when the
given comparison is an objectwise absolute Cartesian equivalence. -/
theorem isCartesianEquivalence_oppositeOver_markedAdjunction_mate_iff
    (X : MarkedSSetOver (nerve C)) (hX : markedAnodyne.rlp (oppositeFunctor.map X.hom))
    (F : C ⥤ MarkedSSet.{u}) (hF : ∀ c, (F.obj c).obj.Quasicategory)
    (hm : ∀ c (e : (Δ[1] : SSet.{u}) ⟶ (F.obj c).obj),
      e ∈ (F.obj c).marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct)
    (a : (L).obj X ⟶ F) :
    IsCartesianEquivalence ((oppositeOver (nerve C)).map ((markedAdjunction.homEquiv X F) a)) ↔
      ∀ c, absoluteCartesianEquivalences (a.app c) := by
  let f := (markedAdjunction.homEquiv X F) a
  have hY : markedAnodyne.rlp (oppositeFunctor.map ((N).obj F).hom) :=
    rlp_op_markedRelativeNerveProjection F hF hm
  refine (isCartesianEquivalence_oppositeOver_iff_vertexFibers hX hY f).trans ⟨?_, ?_⟩
  · intro hf c
    exact (absoluteCartesianEquivalences_markedStrictFiberMap_mate_iff X hX F a c).1
      (hf (nervePoint c))
  · intro hf s
    let c := nerveEquiv (SSet.yonedaEquiv s)
    have hs : nervePoint c = s := by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (SSet.const (nerveEquiv.symm c) : (Δ[0] : SSet.{u}) ⟶ nerve C) =
        SSet.yonedaEquiv s
      rw [SSet.yonedaEquiv_const]
      exact Equiv.symm_apply_apply _ _
    rw [← hs]
    exact (absoluteCartesianEquivalences_markedStrictFiberMap_mate_iff X hX F a c).2 (hf c)


end

end HigherToposTheory.RelativeNerve
