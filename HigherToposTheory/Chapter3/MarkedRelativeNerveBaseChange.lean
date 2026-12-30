module

public import HigherToposTheory.Chapter3.MarkedLimits
public import HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
public import HigherToposTheory.Chapter3.RelativeNerveBaseChange
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import all HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction

/-!
# Base change for the marked relative nerve and its left adjoint

[HTT Remarks 3.2.5.13 and 3.2.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=217)
(April 2017, printed pp. 199–200).

For 3.2.5.13, the marked relative nerve functor `markedRelativeNerveFunctor`, its left
adjoint `RelativeNerve.markedLeftAdjointFunctor` and the adjunction
`RelativeNerve.markedAdjunction` already exist. Here we record that forgetting the
markings recovers the slice functor `relativeNerveFunctor` of Remark 3.2.5.5, whose
functoriality is Remark 3.2.5.4, on the underlying diagrams
(`markedRelativeNerveFunctor_comp_forgetOver`).

For 3.2.5.14 we first prove the marked form of Remark 3.2.5.7. Reindexing a diagram of
marked simplicial sets along `g : C ⥤ D` corresponds to pullback along the sharply
marked nerve map `N(g)♯`. Both projections of a pullback of marked simplicial sets
must be marked, and every edge of `N(C)♯` is marked. An edge of a relative nerve is
marked exactly when its target value is marked, and reindexing keeps that value.
The isomorphism of left adjoints is then the conjugate (mate) of this isomorphism of
right adjoints, as in `RelativeNerveLeftAdjointBaseChange`. Naturality of the marked base-change
isomorphism is derived noncircularly from the unmarked naturality in `RelativeNerveBaseChange` via
`PreservesPullback.iso MarkedSSet.forget` and faithfulness of `MarkedSSet.forget` (Hub `#3087`
item 65, adapted from `Yonoha`,
`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3087#issuecomment-7948600704`).
The left Kan extension `g!` of diagrams of marked simplicial sets exists because these have small
colimits.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- Forgetting markings turns the marked relative nerve functor into the slice functor of
Remark 3.2.5.5 (whose functoriality is Remark 3.2.5.4) applied to the underlying
diagrams. -/
theorem markedRelativeNerveFunctor_comp_forgetOver :
    markedRelativeNerveFunctor (C := C) ⋙ MarkedSSet.forgetOver (nerve C) =
      (Functor.whiskeringRight C MarkedSSet.{u} SSet.{u}).obj MarkedSSet.forget ⋙
        relativeNerveFunctor :=
  rfl

section Reindex

variable (g : C ⥤ D)

/-- Reindexing along `g` as a map of marked relative nerves. -/
def markedRelativeNerveReindex (F : D ⥤ MarkedSSet.{u}) :
    markedRelativeNerve (g ⋙ F) ⟶ markedRelativeNerve F where
  hom := relativeNerveReindex g (F ⋙ MarkedSSet.forget)
  map_mem he := he

@[simp]
theorem markedRelativeNerveReindex_hom (F : D ⥤ MarkedSSet.{u}) :
    (markedRelativeNerveReindex g F).hom = relativeNerveReindex g (F ⋙ MarkedSSet.forget) :=
  rfl

/-- Reindexing commutes with applying a transformation of marked diagrams. -/
@[reassoc]
theorem markedRelativeNerveReindex_naturality {F G : D ⥤ MarkedSSet.{u}} (η : F ⟶ G) :
    markedRelativeNerveMap (Functor.whiskerLeft g η) ≫ markedRelativeNerveReindex g G =
      markedRelativeNerveReindex g F ≫ markedRelativeNerveMap η :=
  MarkedSSet.hom_ext
    (RelativeNerve.relativeNerveReindex_naturality g (Functor.whiskerRight η MarkedSSet.forget))

/-- The marked relative nerve of a reindexed diagram is the pullback of marked
simplicial sets along `N(g)♯`. -/
theorem isPullback_markedRelativeNerveReindex (F : D ⥤ MarkedSSet.{u}) :
    IsPullback (markedRelativeNerveReindex g F) (markedRelativeNerveProjection (g ⋙ F))
      (markedRelativeNerveProjection F) (MarkedSSet.sharp.map (nerveMap g)) :=
  RelativeNerve.isPullback_of_marked_iff (isPullback_relativeNerveReindex g (F ⋙ MarkedSSet.forget))
    fun _ ↦ (and_iff_left (MarkedSSet.mem_sharp_marked _ _)).symm

end Reindex

namespace RelativeNerve

noncomputable section

variable (g : C ⥤ D)

/-- The marked form of HTT Remark 3.2.5.7: reindexing marked diagrams along `g`
corresponds to pullback along `N(g)♯`, naturally in the diagram. Naturality is deduced from the
unmarked naturality of `relativeNerveBaseChangeIso` via `PreservesPullback.iso MarkedSSet.forget`
and faithfulness of `MarkedSSet.forget` (Hub `#3087` item 65, adapted from `Yonoha`,
`#3087#issuecomment-7948600704`). -/
def markedRelativeNerveBaseChangeIso :
    (Functor.whiskeringLeft C D MarkedSSet.{u}).obj g ⋙ markedRelativeNerveFunctor ≅
      markedRelativeNerveFunctor ⋙ Over.pullback (MarkedSSet.sharp.map (nerveMap g)) :=
  NatIso.ofComponents
    (fun F ↦ Over.isoMk (isPullback_markedRelativeNerveReindex g F).isoPullback
      (isPullback_markedRelativeNerveReindex g F).isoPullback_hom_snd) <| by
    intro F G η
    let h (K : D ⥤ MarkedSSet.{u}) := isPullback_markedRelativeNerveReindex g K
    let m : pullback (markedRelativeNerveProjection F) (MarkedSSet.sharp.map (nerveMap g)) ⟶
        pullback (markedRelativeNerveProjection G) (MarkedSSet.sharp.map (nerveMap g)) :=
      ((Over.pullback (MarkedSSet.sharp.map (nerveMap g))).map
        (markedRelativeNerveFunctor.map η)).left
    let mU : pullback (relativeNerveProjection (F ⋙ MarkedSSet.forget)) (nerveMap g) ⟶
        pullback (relativeNerveProjection (G ⋙ MarkedSSet.forget)) (nerveMap g) :=
      ((Over.pullback (nerveMap g)).map
        (relativeNerveFunctor.map (Functor.whiskerRight η MarkedSSet.forget))).left
    let e (K : D ⥤ MarkedSSet.{u}) :=
      PreservesPullback.iso MarkedSSet.forget
        (markedRelativeNerveProjection K) (MarkedSSet.sharp.map (nerveMap g))
    let eHom (K : D ⥤ MarkedSSet.{u}) :
        MarkedSSet.forget.obj
            (pullback (markedRelativeNerveProjection K) (MarkedSSet.sharp.map (nerveMap g))) ⟶
          pullback (relativeNerveProjection (K ⋙ MarkedSSet.forget)) (nerveMap g) :=
      (e K).hom
    have heIso (K : D ⥤ MarkedSSet.{u}) : IsIso (eHom K) := (e K).isIso_hom
    have hfst_e (K : D ⥤ MarkedSSet.{u}) :
        eHom K ≫ pullback.fst (relativeNerveProjection (K ⋙ MarkedSSet.forget)) (nerveMap g) =
          MarkedSSet.forget.map
            (pullback.fst (markedRelativeNerveProjection K) (MarkedSSet.sharp.map (nerveMap g))) :=
      PreservesPullback.iso_hom_fst MarkedSSet.forget
        (markedRelativeNerveProjection K) (MarkedSSet.sharp.map (nerveMap g))
    have hsnd_e (K : D ⥤ MarkedSSet.{u}) :
        eHom K ≫ pullback.snd (relativeNerveProjection (K ⋙ MarkedSSet.forget)) (nerveMap g) =
          MarkedSSet.forget.map
            (pullback.snd (markedRelativeNerveProjection K) (MarkedSSet.sharp.map (nerveMap g))) :=
      PreservesPullback.iso_hom_snd MarkedSSet.forget
        (markedRelativeNerveProjection K) (MarkedSSet.sharp.map (nerveMap g))
    have hcomp (K : D ⥤ MarkedSSet.{u}) :
        MarkedSSet.forget.map (h K).isoPullback.hom ≫ eHom K =
          ((relativeNerveBaseChangeIso g).hom.app (K ⋙ MarkedSSet.forget)).left := by
      apply pullback.hom_ext
      · rw [Category.assoc, hfst_e K]
        have h1 : MarkedSSet.forget.map (h K).isoPullback.hom ≫
            MarkedSSet.forget.map (pullback.fst (markedRelativeNerveProjection K)
              (MarkedSSet.sharp.map (nerveMap g))) =
            MarkedSSet.forget.map (markedRelativeNerveReindex g K) := by
          rw [← MarkedSSet.forget.map_comp, IsPullback.isoPullback_hom_fst]
        exact h1.trans (relativeNerveBaseChangeIso_hom_fst g (K ⋙ MarkedSSet.forget)).symm
      · rw [Category.assoc, hsnd_e K]
        have h1 : MarkedSSet.forget.map (h K).isoPullback.hom ≫
            MarkedSSet.forget.map (pullback.snd (markedRelativeNerveProjection K)
              (MarkedSSet.sharp.map (nerveMap g))) =
            MarkedSSet.forget.map (markedRelativeNerveProjection (g ⋙ K)) := by
          rw [← MarkedSSet.forget.map_comp, IsPullback.isoPullback_hom_snd]
        exact h1.trans (relativeNerveBaseChangeIso_hom_snd g (K ⋙ MarkedSSet.forget)).symm
    have hinter : MarkedSSet.forget.map m ≫ eHom G = eHom F ≫ mU := by
      have hmfst : m ≫ pullback.fst (markedRelativeNerveProjection G) _ =
          pullback.fst (markedRelativeNerveProjection F) (MarkedSSet.sharp.map (nerveMap g)) ≫
            markedRelativeNerveMap η :=
        pullback.lift_fst _ _ _
      have hmsnd : m ≫ pullback.snd (markedRelativeNerveProjection G) _ =
          pullback.snd (markedRelativeNerveProjection F) (MarkedSSet.sharp.map (nerveMap g)) :=
        pullback.lift_snd _ _ _
      have hmUfst : mU ≫ pullback.fst (relativeNerveProjection (G ⋙ MarkedSSet.forget)) _ =
          pullback.fst (relativeNerveProjection (F ⋙ MarkedSSet.forget)) (nerveMap g) ≫
            relativeNerveMap (Functor.whiskerRight η MarkedSSet.forget) :=
        pullback.lift_fst _ _ _
      have hmUsnd : mU ≫ pullback.snd (relativeNerveProjection (G ⋙ MarkedSSet.forget)) _ =
          pullback.snd (relativeNerveProjection (F ⋙ MarkedSSet.forget)) (nerveMap g) :=
        pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · rw [Category.assoc, hfst_e G]
        have h1 : MarkedSSet.forget.map m ≫
            MarkedSSet.forget.map (pullback.fst (markedRelativeNerveProjection G)
              (MarkedSSet.sharp.map (nerveMap g))) =
            MarkedSSet.forget.map (pullback.fst (markedRelativeNerveProjection F)
              (MarkedSSet.sharp.map (nerveMap g))) ≫
              relativeNerveMap (Functor.whiskerRight η MarkedSSet.forget) := by
          rw [← MarkedSSet.forget.map_comp, hmfst, MarkedSSet.forget.map_comp]
          rfl
        exact h1.trans (by rw [Category.assoc, hmUfst, ← Category.assoc, hfst_e F]; rfl)
      · rw [Category.assoc, hsnd_e G]
        have h1 : MarkedSSet.forget.map m ≫
            MarkedSSet.forget.map (pullback.snd (markedRelativeNerveProjection G)
              (MarkedSSet.sharp.map (nerveMap g))) =
            MarkedSSet.forget.map (pullback.snd (markedRelativeNerveProjection F)
              (MarkedSSet.sharp.map (nerveMap g))) := by
          rw [← MarkedSSet.forget.map_comp, hmsnd]
        exact h1.trans (by rw [Category.assoc, hmUsnd, hsnd_e F])
    have hunm := congrArg Over.Hom.left
      ((relativeNerveBaseChangeIso g).hom.naturality (Functor.whiskerRight η MarkedSSet.forget))
    have : IsIso (eHom G) := heIso G
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    change MarkedSSet.forget.map
        (markedRelativeNerveMap (Functor.whiskerLeft g η) ≫ (h G).isoPullback.hom) =
      MarkedSSet.forget.map ((h F).isoPullback.hom ≫ m)
    apply (cancel_mono (eHom G)).1
    have hL : MarkedSSet.forget.map (markedRelativeNerveMap (Functor.whiskerLeft g η) ≫
        (h G).isoPullback.hom) ≫ eHom G =
        relativeNerveMap (Functor.whiskerLeft g (Functor.whiskerRight η MarkedSSet.forget)) ≫
          ((relativeNerveBaseChangeIso g).hom.app (G ⋙ MarkedSSet.forget)).left := by
      rw [MarkedSSet.forget.map_comp, Category.assoc, hcomp G]
      rfl
    have hR : MarkedSSet.forget.map ((h F).isoPullback.hom ≫ m) ≫ eHom G =
        ((relativeNerveBaseChangeIso g).hom.app (F ⋙ MarkedSSet.forget)).left ≫ mU := by
      rw [MarkedSSet.forget.map_comp, Category.assoc, hinter, ← Category.assoc, hcomp F]
      rfl
    exact hL.trans (hunm.trans hR.symm)

/-- The projection of the marked comparison to the original total space is reindexing. -/
theorem markedRelativeNerveBaseChangeIso_hom_fst (F : D ⥤ MarkedSSet.{u}) :
    ((markedRelativeNerveBaseChangeIso g).hom.app F).left ≫
        pullback.fst (markedRelativeNerveProjection F) (MarkedSSet.sharp.map (nerveMap g)) =
      markedRelativeNerveReindex g F :=
  (isPullback_markedRelativeNerveReindex g F).isoPullback_hom_fst

/-- The projection of the marked comparison to the new base is the projection of the
reindexed marked relative nerve. -/
theorem markedRelativeNerveBaseChangeIso_hom_snd (F : D ⥤ MarkedSSet.{u}) :
    ((markedRelativeNerveBaseChangeIso g).hom.app F).left ≫
        pullback.snd (markedRelativeNerveProjection F) (MarkedSSet.sharp.map (nerveMap g)) =
      markedRelativeNerveProjection (g ⋙ F) :=
  (isPullback_markedRelativeNerveReindex g F).isoPullback_hom_snd

/-- The composite adjunction `F⁺•(C) ⋙ L ⊣ g^* ⋙ N⁺•(C)` for a left adjoint `L` of
restriction along `g`. -/
abbrev markedLeftAdjointThenExtendAdjunction {L : (C ⥤ MarkedSSet.{u}) ⥤ (D ⥤ MarkedSSet.{u})}
    (adj : L ⊣ (Functor.whiskeringLeft C D MarkedSSet.{u}).obj g) :
    markedLeftAdjointFunctor ⋙ L ⊣
      (Functor.whiskeringLeft C D MarkedSSet.{u}).obj g ⋙ markedRelativeNerveFunctor :=
  markedAdjunction.comp adj

/-- The composite adjunction `N(g)_! ⋙ F⁺•(D) ⊣ N⁺•(D) ⋙ N(g)^*` on marked simplicial sets
over the nerves, with `N(g)♯` in place of `N(g)`. -/
abbrev markedPushforwardThenLeftAdjointAdjunction :
    Over.map (MarkedSSet.sharp.map (nerveMap g)) ⋙ markedLeftAdjointFunctor (C := D) ⊣
      markedRelativeNerveFunctor ⋙ Over.pullback (MarkedSSet.sharp.map (nerveMap g)) :=
  (Over.mapPullbackAdj (MarkedSSet.sharp.map (nerveMap g))).comp markedAdjunction

/-- HTT Remark 3.2.5.14 for an arbitrary left adjoint `L` of restriction along `g`: the
conjugate of the marked base-change isomorphism. -/
def markedLeftAdjointBaseChangeIsoOfAdjunction
    {L : (C ⥤ MarkedSSet.{u}) ⥤ (D ⥤ MarkedSSet.{u})}
    (adj : L ⊣ (Functor.whiskeringLeft C D MarkedSSet.{u}).obj g) :
    Over.map (MarkedSSet.sharp.map (nerveMap g)) ⋙ markedLeftAdjointFunctor (C := D) ≅
      markedLeftAdjointFunctor ⋙ L :=
  (conjugateIsoEquiv (markedLeftAdjointThenExtendAdjunction g adj)
    (markedPushforwardThenLeftAdjointAdjunction g)).symm (markedRelativeNerveBaseChangeIso g)

/-- The isomorphism of marked left adjoints is conjugate to the marked base-change
isomorphism of right adjoints, which determines it. -/
theorem conjugateIsoEquiv_markedLeftAdjointBaseChangeIsoOfAdjunction
    {L : (C ⥤ MarkedSSet.{u}) ⥤ (D ⥤ MarkedSSet.{u})}
    (adj : L ⊣ (Functor.whiskeringLeft C D MarkedSSet.{u}).obj g) :
    conjugateIsoEquiv (markedLeftAdjointThenExtendAdjunction g adj)
        (markedPushforwardThenLeftAdjointAdjunction g)
        (markedLeftAdjointBaseChangeIsoOfAdjunction g adj) =
      markedRelativeNerveBaseChangeIso g :=
  Equiv.apply_symm_apply _ _

/-- The unit description of the marked conjugate. -/
theorem unit_markedLeftAdjointBaseChangeIsoOfAdjunction_hom
    {L : (C ⥤ MarkedSSet.{u}) ⥤ (D ⥤ MarkedSSet.{u})}
    (adj : L ⊣ (Functor.whiskeringLeft C D MarkedSSet.{u}).obj g) (X : MarkedSSetOver (nerve C)) :
    markedAdjunction.unit.app X ≫
        markedRelativeNerveFunctor.map (adj.unit.app (markedLeftAdjointFunctor.obj X)) ≫
          (markedRelativeNerveBaseChangeIso g).hom.app (L.obj (markedLeftAdjointFunctor.obj X)) =
      (Over.mapPullbackAdj (MarkedSSet.sharp.map (nerveMap g))).unit.app X ≫
        (Over.pullback (MarkedSSet.sharp.map (nerveMap g))).map
          (markedAdjunction.unit.app ((Over.map (MarkedSSet.sharp.map (nerveMap g))).obj X)) ≫
          (Over.pullback (MarkedSSet.sharp.map (nerveMap g))).map
            (markedRelativeNerveFunctor.map
              ((markedLeftAdjointBaseChangeIsoOfAdjunction g adj).hom.app X)) := by
  have h := unit_conjugateEquiv_symm (markedLeftAdjointThenExtendAdjunction g adj)
    (markedPushforwardThenLeftAdjointAdjunction g) (markedRelativeNerveBaseChangeIso g).hom X
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app, Category.assoc] at h
  exact h.trans (Category.assoc _ _ _)

/-- HTT Remark 3.2.5.14: `F⁺•(D)` after composition with `N(g)` is canonically
isomorphic to left Kan extension `g!` after `F⁺•(C)`. -/
def markedLeftAdjointBaseChangeIso :
    Over.map (MarkedSSet.sharp.map (nerveMap g)) ⋙ markedLeftAdjointFunctor (C := D) ≅
      markedLeftAdjointFunctor ⋙ g.lan :=
  markedLeftAdjointBaseChangeIsoOfAdjunction g (g.lanAdjunction MarkedSSet.{u})

/-- The left Kan extension version is the conjugate of the marked base-change
isomorphism. -/
theorem conjugateIsoEquiv_markedLeftAdjointBaseChangeIso :
    conjugateIsoEquiv (markedLeftAdjointThenExtendAdjunction g (g.lanAdjunction MarkedSSet.{u}))
        (markedPushforwardThenLeftAdjointAdjunction g) (markedLeftAdjointBaseChangeIso g) =
      markedRelativeNerveBaseChangeIso g :=
  conjugateIsoEquiv_markedLeftAdjointBaseChangeIsoOfAdjunction g _

end

end RelativeNerve

end HigherToposTheory
