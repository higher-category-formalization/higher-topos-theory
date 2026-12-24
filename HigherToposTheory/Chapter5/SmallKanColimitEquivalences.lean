module

public import HigherToposTheory.Chapter5.SmallKanColimitSubdiagrams
public import HigherToposTheory.Chapter5.SmallFilteredPosets
import all HigherToposTheory.Chapter5.SmallFilteredPosets
import all HigherToposTheory.Chapter5.SmallKanColimitSubdiagrams
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import Mathlib.Order.TransfiniteIteration
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Small filtered subposets preserving Kan colimit equivalences

[HTT Lemma 5.5.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=492)
(April 2017, printed pp. 474–475).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w q

namespace HigherToposTheory.SmallKanColimitEquivalences

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Matching

variable {A B : SSet.{u}} (i : A ⟶ B)

private abbrev SquareSpace {X Y : SSet.{u}} (p : X ⟶ Y) :=
  (liftingMatch i p).pt

/-- The map on spaces of boundary lifting problems induced by a commuting square. -/
private def mapSquareSpace {X Y X' Y' : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (a : X ⟶ X') (b : Y ⟶ Y') (h : p ≫ b = a ≫ p') :
    SquareSpace i p ⟶ SquareSpace i p' :=
  pullback.map ((ihom A).map p) ((pre i).app Y) ((ihom A).map p') ((pre i).app Y')
    ((ihom A).map a) ((ihom B).map b) ((ihom A).map b)
    (by rw [← Functor.map_comp, h, Functor.map_comp]) ((pre i).naturality b)

@[reassoc]
private theorem mapSquareSpace_fst {X Y X' Y' : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (a : X ⟶ X') (b : Y ⟶ Y') (h : p ≫ b = a ≫ p') :
    mapSquareSpace i a b h ≫ (liftingMatch i p').fst = (liftingMatch i p).fst ≫ (ihom A).map a :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem mapSquareSpace_snd {X Y X' Y' : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (a : X ⟶ X') (b : Y ⟶ Y') (h : p ≫ b = a ≫ p') :
    mapSquareSpace i a b h ≫ (liftingMatch i p').snd = (liftingMatch i p).snd ≫ (ihom B).map b :=
  pullback.lift_snd _ _ _

private theorem mapSquareSpace_lift {X Y X' Y' : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (a : X ⟶ X') (b : Y ⟶ Y') (h : p ≫ b = a ≫ p') :
    (liftingMatch i p).π ≫ mapSquareSpace i a b h = (ihom B).map a ≫ (liftingMatch i p').π := by
  refine (liftingMatch i p').isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, mapSquareSpace_fst, ← Category.assoc, Functor.PullbackObjObj.π_fst,
      Category.assoc, Functor.PullbackObjObj.π_fst]
    exact ((pre i).naturality a).symm
  · rw [Category.assoc, mapSquareSpace_snd, ← Category.assoc, Functor.PullbackObjObj.π_snd,
      Category.assoc, Functor.PullbackObjObj.π_snd]
    change (ihom B).map p ≫ (ihom B).map b = (ihom B).map a ≫ (ihom B).map p'
    rw [← Functor.map_comp, ← Functor.map_comp, h]

variable {J : Type v} [Category.{w} J] {X Y : J ⥤ SSet.{u}} (f : X ⟶ Y)

private def squareDiagram : J ⥤ SSet.{u} where
  obj j := SquareSpace i (f.app j)
  map g := mapSquareSpace i (X.map g) (Y.map g) (f.naturality g).symm
  map_id j := by
    apply (liftingMatch i (f.app j)).isPullback.hom_ext
    · rw [mapSquareSpace_fst, X.map_id, (ihom A).map_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [mapSquareSpace_snd, Y.map_id, (ihom B).map_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_comp {j k l} e g := by
    apply (liftingMatch i (f.app l)).isPullback.hom_ext
    · conv_rhs => rw [Category.assoc, mapSquareSpace_fst, ← Category.assoc, mapSquareSpace_fst,
        Category.assoc]
      rw [mapSquareSpace_fst, X.map_comp, Functor.map_comp]
    · conv_rhs => rw [Category.assoc, mapSquareSpace_snd, ← Category.assoc, mapSquareSpace_snd,
        Category.assoc]
      rw [mapSquareSpace_snd, Y.map_comp, Functor.map_comp]

private def squareCocone [HasColimit X] [HasColimit Y] : Cocone (squareDiagram i f) where
  pt := SquareSpace i (colimMap f)
  ι :=
    { app j := mapSquareSpace i (colimit.ι X j) (colimit.ι Y j) (ι_colimMap f j).symm
      naturality j k e := by
        simp only [Functor.const_obj_map]
        apply (liftingMatch i (colimMap f)).isPullback.hom_ext
        · rw [Category.assoc, mapSquareSpace_fst, ← Category.assoc]
          change (mapSquareSpace i (X.map e) (Y.map e) (f.naturality e).symm ≫
              (liftingMatch i (f.app k)).fst) ≫ (ihom A).map (colimit.ι X k) = _
          rw [mapSquareSpace_fst, Category.assoc, ← Functor.map_comp, colimit.w]
          exact (mapSquareSpace_fst i _ _ _).symm.trans
            (congrArg (· ≫ (liftingMatch i (colimMap f)).fst) (Category.comp_id _).symm)
        · rw [Category.assoc, mapSquareSpace_snd, ← Category.assoc]
          change (mapSquareSpace i (X.map e) (Y.map e) (f.naturality e).symm ≫
              (liftingMatch i (f.app k)).snd) ≫ (ihom B).map (colimit.ι Y k) = _
          rw [mapSquareSpace_snd, Category.assoc, ← Functor.map_comp, colimit.w]
          exact (mapSquareSpace_snd i _ _ _).symm.trans
            (congrArg (· ≫ (liftingMatch i (colimMap f)).snd) (Category.comp_id _).symm) }

private abbrev diagramPullback :=
  pullback (Functor.whiskerRight f (ihom A)) (Functor.whiskerLeft Y (pre i))

private def evalSquareIso (j : J) : (diagramPullback i f).obj j ≅ SquareSpace i (f.app j) :=
  asIso (pullbackComparison ((evaluation J SSet.{u}).obj j)
    (Functor.whiskerRight f (ihom A)) (Functor.whiskerLeft Y (pre i)))

@[reassoc]
private theorem evalSquareIso_fst (j : J) :
    (evalSquareIso i f j).hom ≫ (liftingMatch i (f.app j)).fst =
      (pullback.fst (Functor.whiskerRight f (ihom A)) (Functor.whiskerLeft Y (pre i))).app j :=
  pullbackComparison_comp_fst ((evaluation J SSet.{u}).obj j) _ _

@[reassoc]
private theorem evalSquareIso_snd (j : J) :
    (evalSquareIso i f j).hom ≫ (liftingMatch i (f.app j)).snd =
      (pullback.snd (Functor.whiskerRight f (ihom A)) (Functor.whiskerLeft Y (pre i))).app j :=
  pullbackComparison_comp_snd ((evaluation J SSet.{u}).obj j) _ _

private def diagramPullbackIso : diagramPullback i f ≅ squareDiagram i f :=
  NatIso.ofComponents (evalSquareIso i f) (by
    intro j k e
    apply (liftingMatch i (f.app k)).isPullback.hom_ext
    · change ((diagramPullback i f).map e ≫ (evalSquareIso i f k).hom) ≫ _ =
          ((evalSquareIso i f j).hom ≫ mapSquareSpace i (X.map e) (Y.map e) (f.naturality e).symm) ≫ _
      rw [Category.assoc, evalSquareIso_fst, Category.assoc, mapSquareSpace_fst,
        evalSquareIso_fst_assoc]
      exact (pullback.fst (Functor.whiskerRight f (ihom A)) (Functor.whiskerLeft Y (pre i))).naturality e
    · change ((diagramPullback i f).map e ≫ (evalSquareIso i f k).hom) ≫ _ =
          ((evalSquareIso i f j).hom ≫ mapSquareSpace i (X.map e) (Y.map e) (f.naturality e).symm) ≫ _
      rw [Category.assoc, evalSquareIso_snd, Category.assoc, mapSquareSpace_snd,
        evalSquareIso_snd_assoc]
      exact (pullback.snd (Functor.whiskerRight f (ihom A)) (Functor.whiskerLeft Y (pre i))).naturality e)

private def pullbackCocone [HasColimit X] [HasColimit Y] : Cocone (diagramPullback i f) :=
  simplicialPullbackCocone (Functor.whiskerRight f (ihom A)) (Functor.whiskerLeft Y (pre i))
    ((ihom A).mapCocone (colimit.cocone X)) ((ihom B).mapCocone (colimit.cocone Y))
    ((ihom A).mapCocone (colimit.cocone Y)) ((ihom A).map (colimMap f))
    ((pre i).app (colimit Y))
    (fun j ↦ by
      change (ihom A).map (f.app j) ≫ (ihom A).map (colimit.ι Y j) =
        (ihom A).map (colimit.ι X j) ≫ (ihom A).map (colimMap f)
      rw [← Functor.map_comp, ← Functor.map_comp, ι_colimMap])
    (fun j ↦ ((pre i).naturality (colimit.ι Y j)).symm)

private def isColimit_squareCocone {J : Type u} [SmallCategory J] [IsFiltered J]
    {X Y : J ⥤ SSet.{u}} (f : X ⟶ Y) [A.Finite] [B.Finite] :
    IsColimit (squareCocone i f) := by
  have hc : IsColimit (pullbackCocone i f) :=
    isColimit_simplicialPullbackCocone _ _ _ _ _ _ _ _ _
      (isColimitOfPreserves (ihom A) (colimit.isColimit X))
      (isColimitOfPreserves (ihom B) (colimit.isColimit Y))
      (isColimitOfPreserves (ihom A) (colimit.isColimit Y))
  let e := diagramPullbackIso i f
  let c : Cocone (squareDiagram i f) := (Cocone.precompose e.inv).obj (pullbackCocone i f)
  let hc' : IsColimit c := (IsColimit.precomposeHomEquiv e.symm _).symm hc
  refine hc'.ofIsoColimit (Cocone.ext (Iso.refl _) fun j ↦ ?_)
  change e.inv.app j ≫ (pullbackCocone i f).ι.app j ≫ 𝟙 _ = (squareCocone i f).ι.app j
  rw [Category.comp_id]
  apply (cancel_epi (e.hom.app j)).mp
  rw [Iso.hom_inv_id_app_assoc]
  apply (liftingMatch i (colimMap f)).isPullback.hom_ext
  · have hleft : (pullbackCocone i f).ι.app j ≫ (liftingMatch i (colimMap f)).fst =
        (pullback.fst (Functor.whiskerRight f (ihom A)) (Functor.whiskerLeft Y (pre i))).app j ≫
          (ihom A).map (colimit.ι X j) :=
      pullback.lift_fst _ _ _
    rw [hleft, Category.assoc]
    change _ = (evalSquareIso i f j).hom ≫
      mapSquareSpace i (colimit.ι X j) (colimit.ι Y j) (ι_colimMap f j).symm ≫
        (liftingMatch i (colimMap f)).fst
    rw [mapSquareSpace_fst, evalSquareIso_fst_assoc]
  · have hright : (pullbackCocone i f).ι.app j ≫ (liftingMatch i (colimMap f)).snd =
        (pullback.snd (Functor.whiskerRight f (ihom A)) (Functor.whiskerLeft Y (pre i))).app j ≫
          (ihom B).map (colimit.ι Y j) :=
      pullback.lift_snd _ _ _
    rw [hright, Category.assoc]
    change _ = (evalSquareIso i f j).hom ≫
      mapSquareSpace i (colimit.ι X j) (colimit.ι Y j) (ι_colimMap f j).symm ≫
        (liftingMatch i (colimMap f)).snd
    rw [mapSquareSpace_snd, evalSquareIso_snd_assoc]


/-- The cocone on squares uses the original colimit legs on both sides. -/
private theorem squareCocone_lift [HasColimit X] [HasColimit Y] (j : J) :
    (liftingMatch i (f.app j)).π ≫ (squareCocone i f).ι.app j =
      (ihom B).map (colimit.ι X j) ≫ (liftingMatch i (colimMap f)).π :=
  mapSquareSpace_lift i (colimit.ι X j) (colimit.ι Y j) (ι_colimMap f j).symm

end Matching

section Components

variable {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i] (p : X ⟶ Y)
  [X.KanComplex] [Y.KanComplex]

private theorem hasSmallSquareComponents [A.Finite] [B.Finite]
    {τ : Cardinal.{q}} [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ)
    (hX : ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M τ ∧
      ∃ a : M ⟶ X, HasSimplicialHomotopyInverse a)
    (hY : ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M τ ∧
      ∃ a : M ⟶ Y, HasSimplicialHomotopyInverse a) :
    HasCardinalLT (π₀ (SquareSpace i p)) τ := by
  let D := liftingMatch i p
  let : Fibration ((pre i).app Y) := inferInstance
  let : Fibration D.fst := kanFibration_pullback_fst ((ihom A).map p) ((pre i).app Y)
  obtain ⟨M, _, hM, a, ha⟩ := hX
  obtain ⟨N, hNKan, hN, b, hb⟩ := hY
  let : N.KanComplex := hNKan
  apply hasCardinalLT_components_of_fibration D.fst
    (hasCardinalLT_finiteSimplicialMapClasses_of_model (K := A) hτ hM a ha)
  intro z
  let a₀ := (functionSpaceVertexEquiv A X).symm z
  let e := pullbackRightPullbackFstIso ((ihom A).map p) ((pre i).app Y) (SSet.yonedaEquiv.symm z)
  let e' := pullbackSymmetry
    (SSet.yonedaEquiv.symm z ≫ (ihom A).map p) ((pre i).app Y)
  have h : SSet.yonedaEquiv.symm z ≫ (ihom A).map p = functionSpaceDiagramPoint (a₀ ≫ p) := by
    have hv : functionSpaceDiagramPoint a₀ = SSet.yonedaEquiv.symm z :=
      congrArg SSet.yonedaEquiv.symm ((functionSpaceVertexEquiv A X).apply_symm_apply z)
    exact (congrArg (· ≫ (ihom A).map p) hv.symm).trans (diagramPoint_post a₀ p)
  let iso := pullbackSymmetry D.fst (SSet.yonedaEquiv.symm z) ≪≫ e ≪≫ e' ≪≫
    pullback.congrHom (f₁ := (pre i).app Y) rfl h
  exact (hasCardinalLT_iff_of_equiv (π₀Functor.mapIso iso).toEquiv τ).mpr
    (hasCardinalLT_restrictionFiberComponents_of_model i (a₀ ≫ p) b hb hτ hN)

private theorem surjective_liftComponents (h : HasSimplicialHomotopyInverse p) :
    Function.Surjective (mapπ₀ (liftingMatch i p).π) := by
  let D := liftingMatch i p
  let u₀ := (ihom A).map p
  let v₀ := (pre i).app Y
  let : Fibration v₀ := inferInstanceAs (Fibration ((pre i).app Y))
  have hMap (T : SSet.{u}) : HasSimplicialHomotopyInverse ((ihom T).map p) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mp
      (((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan p).mpr h).ihom_map T)
  have hId (T : SSet.{u}) : HasSimplicialHomotopyInverse (𝟙 T) :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ (𝟙 T))
  let m := pullback.map v₀ u₀ v₀ (𝟙 _) (𝟙 _) u₀ (𝟙 _) (by simp) (by simp)
  have hm : HasSimplicialHomotopyInverse m :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      (p := v₀) (p' := v₀) (t := u₀) (t' := 𝟙 _)
      u₀ (𝟙 _) (𝟙 _) (by simp) (by simp) (hMap A) (hId _) (hId _)
  let e := pullbackSymmetry u₀ v₀
  let e' := asIso (pullback.fst v₀ (𝟙 _))
  have hproj : e.hom ≫ m ≫ e'.hom = D.snd := by
    change e.hom ≫ m ≫ pullback.fst v₀ (𝟙 _) = _
    simp [m, e]
    rfl
  have hinj : Function.Injective (mapπ₀ D.snd) := by
    rw [← hproj]
    have hh : mapπ₀ (e.hom ≫ m ≫ e'.hom) = mapπ₀ e'.hom ∘ mapπ₀ m ∘ mapπ₀ e.hom := by
      funext x
      exact (mapπ₀_comp_apply _ _ x).trans (mapπ₀_comp_apply _ _ _)
    rw [hh]
    exact (π₀Functor.mapIso e').toEquiv.injective.comp
      ((componentEquivOfHomotopyInverse hm).injective.comp (π₀Functor.mapIso e).toEquiv.injective)
  intro x
  obtain ⟨z, hz⟩ := (componentEquivOfHomotopyInverse (hMap B)).surjective (mapπ₀ D.snd x)
  refine ⟨z, hinj ?_⟩
  rw [← mapπ₀_comp_apply, D.π_snd]
  exact hz

end Components

section Stages

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  {X Y : J ⥤ SSet.{u}} (f : X ⟶ Y)

private theorem exists_later_liftComponent
    (hX : ∀ a, (X.obj a).KanComplex) (hY : ∀ a, (Y.obj a).KanComplex)
    (h : HasSimplicialHomotopyInverse (colimMap f))
    (a : J) (n : ℕ) (x : π₀ (SquareSpace (boundary n).ι (f.app a))) :
    ∃ (b : J) (e : a ⟶ b) (z : π₀ ((ihom Δ[n]).obj (X.obj b))),
      mapπ₀ (liftingMatch (boundary n).ι (f.app b)).π z =
        mapπ₀ ((squareDiagram (boundary n).ι f).map e) x := by
  let i := (boundary n).ι
  let c := π₀Functor.mapCocone (squareCocone i f)
  let d := π₀Functor.mapCocone ((ihom Δ[n]).mapCocone (colimit.cocone X))
  have hc : IsColimit c := isColimit_simplicialComponents (isColimit_squareCocone i f)
  have hd : IsColimit d := isColimit_simplicialComponents
    (isColimitOfPreserves (ihom Δ[n]) (colimit.isColimit X))
  let : (colimit X).KanComplex := kanComplex_colimit_of_filtered X hX
  let : (colimit Y).KanComplex := kanComplex_colimit_of_filtered Y hY
  obtain ⟨v, hv⟩ := surjective_liftComponents i (colimMap f) h (c.ι.app a x)
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit hd v
  have hEq : c.ι.app a x = c.ι.app j (mapπ₀ (liftingMatch i (f.app j)).π z) := by
    change mapπ₀ (liftingMatch i (colimMap f)).π v = _ at hv
    change mapπ₀ ((ihom Δ[n]).map (colimit.ι X j)) z = v at hz
    change c.ι.app a x = mapπ₀ ((squareCocone i f).ι.app j)
      (mapπ₀ (liftingMatch i (f.app j)).π z)
    rw [← hv, ← mapπ₀_comp_apply, squareCocone_lift, mapπ₀_comp_apply, hz]
  obtain ⟨b, e, g, hb⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc).mp hEq
  refine ⟨b, e, mapπ₀ ((ihom Δ[n]).map (X.map g)) z, ?_⟩
  change mapπ₀ ((squareDiagram i f).map e) x = mapπ₀ ((squareDiagram i f).map g)
    (mapπ₀ (liftingMatch i (f.app j)).π z) at hb
  rw [hb, ← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
  exact congrArg (fun k ↦ mapπ₀ k z)
    (mapSquareSpace_lift i (X.map g) (Y.map g) (f.naturality g).symm).symm

end Stages

section Subposet

variable {I : Type u} [PartialOrder I] {X Y : I ⥤ SSet.{u}} (f : X ⟶ Y)

private abbrev restrictionInclusion (U : Set I) : U ⥤ I :=
  U.mono_coe.functor

private def hasLaterLifts (U : Set I) : Prop :=
  ∀ (a : U) (n : ℕ) (x : π₀ (SquareSpace (boundary n).ι (f.app a.val))),
    ∃ (b : U) (e : a.val ⟶ b.val) (z : π₀ ((ihom Δ[n]).obj (X.obj b.val))),
      mapπ₀ (liftingMatch (boundary n).ι (f.app b.val)).π z =
        mapπ₀ ((squareDiagram (boundary n).ι f).map e) x

private theorem hasHomotopyInverse_restriction (U : Set I) [IsFiltered U]
    (hX : ∀ a, (X.obj a).KanComplex) (hY : ∀ a, (Y.obj a).KanComplex)
    (hU : hasLaterLifts f U) :
    HasSimplicialHomotopyInverse (colimMap (Functor.whiskerLeft (restrictionInclusion U) f)) := by
  let inc := restrictionInclusion U
  let g := Functor.whiskerLeft inc f
  let X' := inc ⋙ X
  let Y' := inc ⋙ Y
  let : (colimit X').KanComplex := kanComplex_colimit_of_filtered X' (fun a ↦ hX a.val)
  let : (colimit Y').KanComplex := kanComplex_colimit_of_filtered Y' (fun a ↦ hY a.val)
  apply hasHomotopyInverse_of_boundarySquareSurjective (colimMap g)
  intro n y
  let i := (boundary n).ι
  let c := π₀Functor.mapCocone (squareCocone i g)
  have hc : IsColimit c := isColimit_simplicialComponents (isColimit_squareCocone i g)
  obtain ⟨a, x, hx⟩ := Types.jointly_surjective_of_isColimit hc y
  obtain ⟨b, e, z, hz⟩ := hU a n x
  let e' : a ⟶ b := homOfLE (leOfHom e)
  have he : inc.map e' = e := Subsingleton.elim _ _
  have hz' : mapπ₀ (liftingMatch i (g.app b)).π z =
      mapπ₀ ((squareDiagram i g).map e') x := by
    change mapπ₀ (liftingMatch i (f.app b.val)).π z =
      mapπ₀ (mapSquareSpace i (X.map (inc.map e')) (Y.map (inc.map e'))
        (f.naturality (inc.map e')).symm) x
    rw [he]
    exact hz
  refine ⟨mapπ₀ ((ihom Δ[n]).map (colimit.ι X' b)) z, ?_⟩
  rw [← mapπ₀_comp_apply, ← squareCocone_lift i g b, mapπ₀_comp_apply, hz']
  exact (ConcreteCategory.congr_hom (c.w e') x).trans hx

end Subposet

section Closure

open Cardinal

variable {I : Type u} [PartialOrder I] {κ τ : Cardinal.{q}}
  [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered I κ]

private theorem exists_small_filtered_stable_superset
    (hκτ : κ < τ) (hSharp : HasSharpCardinalBound κ τ)
    (extra : Set I → Set I)
    (hExtra : ∀ U : Set I, HasCardinalLT U τ → HasCardinalLT (extra U) τ)
    (seed : Set I) (hSeed : HasCardinalLT seed τ) :
    ∃ U : Set I, seed ⊆ U ∧ HasCardinalLT U τ ∧ IsCardinalFiltered U κ ∧
      ∃ stage : κ.ord.ToType → Set I, U = ⋃ j, stage j ∧ (∀ j, extra (stage j) ⊆ U) := by
  classical
  have hω := (Fact.out : τ.IsRegular).aleph0_le
  choose hull hHull hFiltered hSmall using fun (A : Set I) (hA : HasCardinalLT A τ) ↦
    exists_small_filtered_superset hSharp (A ∪ extra A) (hasCardinalLT_union hω hA (hExtra A hA))
  let step (A : Set I) : Set I := if h : HasCardinalLT A τ then hull A h else A
  have hStep {A : Set I} (hA : HasCardinalLT A τ) : step A = hull A hA :=
    dite_eq_left hA
  have hInflate (A : Set I) : A ⊆ step A := by
    by_cases hA : HasCardinalLT A τ
    · rw [hStep hA]
      exact Set.subset_union_left.trans (hHull A hA)
    · exact (show step A = A from dite_eq_right hA).symm ▸ Set.Subset.rfl
  let O := κ.ord.ToType
  let : Nonempty O := Cardinal.nonempty_ord_toType (c := κ) (Cardinal.IsRegular.ne_zero Fact.out)
  let : OrderBot O := WellFoundedLT.toOrderBot O
  let : NoMaxOrder O := Cardinal.noMaxOrder (IsRegular.aleph0_le Fact.out)
  let stage (j : O) := supTransfiniteIterate step j seed
  have hMono : Monotone stage := supTransfiniteIterate_monotone _ hInflate
  have hO : HasCardinalLT O τ := by simpa [O, hasCardinalLT_iff_cardinal_mk_lt] using hκτ
  have hStage (j : O) : HasCardinalLT (stage j) τ := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
      simpa only [stage, supTransfiniteIterate_of_isMin _ _ hj] using hSeed
    | succ j hj ih =>
      change HasCardinalLT (supTransfiniteIterate step (Order.succ j) seed : Set I) τ
      rw [supTransfiniteIterate_succ, show supTransfiniteIterate step j seed = stage j from rfl,
        hStep ih]
      exact hSmall _ _
    | isSuccLimit j hj ih =>
      change HasCardinalLT (supTransfiniteIterate step j seed : Set I) τ
      rw [supTransfiniteIterate_limit _ _ hj, Set.iSup_eq_iUnion]
      exact hasCardinalLT_iUnion _
        (hO.of_injective Subtype.val Subtype.val_injective) (fun k ↦ ih k.val k.prop)
  let U : Set I := ⋃ j : O, stage j
  have hInc (j : O) : stage j ⊆ U := Set.subset_iUnion stage j
  have hSucc (j : O) : stage (Order.succ j) = hull (stage j) (hStage j) :=
    (supTransfiniteIterate_succ step seed j).trans (hStep (hStage j))
  have hUFilt : IsCardinalFiltered U κ := by
    apply isCardinalFiltered_of_upperBounds
    intro K g hK
    have hs (k : K) : ∃ j : O, (g k).val ∈ stage j := Set.mem_iUnion.mp (g k).prop
    choose j hj using hs
    let m := IsCardinalFiltered.max j hK
    let a (k : K) : hull (stage m) (hStage m) :=
      ⟨(g k).val, hHull _ _ (Or.inl
        (hMono (leOfHom (IsCardinalFiltered.toMax j hK k)) (hj k)))⟩
    let : IsCardinalFiltered (hull (stage m) (hStage m)) κ := hFiltered _ _
    let b := IsCardinalFiltered.max a hK
    have hb : b.val ∈ stage (Order.succ m) := by
      rw [hSucc m]
      exact b.prop
    exact ⟨⟨b.val, hInc _ hb⟩, fun k ↦ leOfHom (IsCardinalFiltered.toMax a hK k)⟩
  have hZero : seed = stage ⊥ := (supTransfiniteIterate_bot _ _).symm
  refine ⟨U, hZero ▸ hInc ⊥, hasCardinalLT_iUnion _ hO hStage, hUFilt, stage, rfl, ?_⟩
  intro j b hb
  apply hInc (Order.succ j)
  rw [hSucc j]
  exact hHull _ _ (Or.inr hb)

end Closure

/-- The strict-cardinal form of HTT Lemma 5.5.4.3. The colimit maps are the
original maps of the restricted natural transformations. The required
inequality κ < τ is explicit because the printed power bound also allows
equality at a strongly inaccessible cardinal. -/
theorem exists_smallFilteredSubposet_colimitEquivalences
    {I : Type u} [PartialOrder I] {Γ : Type w} {κ τ : Cardinal.{q}}
    [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered I κ]
    (hκτ : κ < τ) (hSharp : HasSharpCardinalBound κ τ) (hτ : Cardinal.aleph0 < τ)
    (hΓ : HasCardinalLT Γ τ)
    (X Y : Γ → I ⥤ SSet.{u}) (f : ∀ γ, X γ ⟶ Y γ)
    (hX : ∀ γ a, ((X γ).obj a).KanComplex) (hY : ∀ γ a, ((Y γ).obj a).KanComplex)
    (hModelX : ∀ γ a, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M τ ∧
      ∃ m : M ⟶ (X γ).obj a, HasSimplicialHomotopyInverse m)
    (hModelY : ∀ γ a, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M τ ∧
      ∃ m : M ⟶ (Y γ).obj a, HasSimplicialHomotopyInverse m)
    (hColimit : ∀ γ, HasSimplicialHomotopyInverse (colimMap (f γ)))
    (seed : Set I) (hSeed : HasCardinalLT seed τ) :
    ∃ U : Set I, seed ⊆ U ∧ HasCardinalLT U τ ∧ IsCardinalFiltered U κ ∧
      ∀ γ, HasSimplicialHomotopyInverse (colimMap (Functor.whiskerLeft U.mono_coe.functor (f γ))) := by
  classical
  let : IsFiltered I := isFiltered_of_isCardinalFiltered I κ
  let Sq (a : I) (γ : Γ) (n : ℕ) := π₀ (SquareSpace (boundary n).ι ((f γ).app a))
  choose b e z hLift using fun (a : I) (γ : Γ) (n : ℕ) (x : Sq a γ n) ↦
    exists_later_liftComponent (f γ) (hX γ) (hY γ) (hColimit γ) a n x
  let Data (V : Set I) := Σ a : V, Σ γ : Γ, Σ n : ℕ, Sq a.val γ n
  let target (V : Set I) : Data V → I :=
    fun d ↦ b d.1.val d.2.1 d.2.2.1 d.2.2.2
  let extra (V : Set I) : Set I := Set.range (target V)
  have hN : HasCardinalLT ℕ τ := by
    rw [HasCardinalLT, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'.{0, q}]
    exact hτ
  have hExtra (V : Set I) (hV : HasCardinalLT V τ) : HasCardinalLT (extra V) τ := by
    have hData : HasCardinalLT (Data V) τ := hasCardinalLT_sigma _ τ hV fun a ↦
      hasCardinalLT_sigma _ τ hΓ fun γ ↦ hasCardinalLT_sigma _ τ hN fun n ↦ by
        let : ((X γ).obj a.val).KanComplex := hX γ a.val
        let : ((Y γ).obj a.val).KanComplex := hY γ a.val
        exact hasSmallSquareComponents (boundary n).ι ((f γ).app a.val) hτ
          (hModelX γ a.val) (hModelY γ a.val)
    exact hData.of_surjective (Set.rangeFactorization (target V)) Set.rangeFactorization_surjective
  obtain ⟨U, hSU, hU, hFiltered, stage, hStage, hExtraStage⟩ :=
    exists_small_filtered_stable_superset hκτ hSharp extra hExtra seed hSeed
  let : IsCardinalFiltered U κ := hFiltered
  let : IsFiltered U := isFiltered_of_isCardinalFiltered U κ
  refine ⟨U, hSU, hU, hFiltered, fun γ ↦
    hasHomotopyInverse_restriction (f γ) U (hX γ) (hY γ) ?_⟩
  intro a n x
  have ha : a.val ∈ ⋃ j, stage j :=
    (congrArg (a.val ∈ ·) hStage) ▸ a.prop
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
  let d : Data (stage j) := ⟨⟨a.val, hj⟩, γ, n, x⟩
  have hd : b a.val γ n x ∈ extra (stage j) := ⟨d, rfl⟩
  exact ⟨⟨b a.val γ n x, hExtraStage j hd⟩, e a.val γ n x, z a.val γ n x, hLift a.val γ n x⟩


end

end HigherToposTheory.SmallKanColimitEquivalences
