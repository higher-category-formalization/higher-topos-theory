module

public import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowRelativePushout
import all HigherToposTheory.Chapter6.KanArrowPushout
import all HigherToposTheory.Chapter1.KanModelStructure
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalKanModelGap
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.StrictKanSquareSections
import all HigherToposTheory.Chapter5.CompactLeftFibrationBaseChange
import all HigherToposTheory.Chapter3.RelativeNerveFibrations
import HigherToposTheory.Chapter3.RelativeNerveCovariantFibrations
import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowModelPushout
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Cartesian realization of diagrams of Kan arrows

Evaluation at the last vertex gives a fibrational model on each simplex of
the relative nerve. This lets us use Kan right properness on the actual
realization maps.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Opposite SSet HomotopicalAlgebra
open MorphismProperty (monomorphisms)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

local instance cartesianRealizationKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem sectionRestriction_of_anodyne {A B X Y : SSet.{u}}
    {i : A ⟶ B} (hi : SSet.anodyneExtensions i) {p : X ⟶ Y} [Fibration p]
    (b : B ⟶ Y) : HasSimplicialHomotopyInverse (sectionSpaceRestriction i p b) := by
  let H := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  obtain ⟨_, _, _, hpb⟩ := isPullback_sectionSpaceRestriction i p b H
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  apply (monomorphisms SSet.{u}).rlp.of_isPullback hpb
  let : Mono i := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences i).1 hi |>.1
  let : Cofibration i := (SSet.modelCategoryQuillen.cofibration_iff i).2 inferInstance
  exact (originalKanHomGap i p H).2 (Or.inl ((weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions hi)))

private theorem hasLift_of_sectionRestriction {A B X Y : SSet.{u}} {i : A ⟶ B} [Mono i]
    {p : X ⟶ Y} (hp : leftFibrations p) {a : A ⟶ X} {b : B ⟶ Y} (sq : CommSq a i p b)
    (he : HasSimplicialHomotopyInverse (sectionSpaceRestriction i p b)) : sq.HasLift := by
  let P := (Δ[0] : SSet.{u})
  let r := sectionSpaceRestriction i p b
  let s := (sectionSpaceHomEquiv p (i ≫ b) P).symm
    ⟨fst A P ≫ a, by simpa only [Category.assoc] using congrArg (fst A P ≫ ·) sq.w⟩
  let : Fibration r := fibration_sectionSpaceRestriction_of_leftFibrations hp i b
  let : WeakEquivalence r := (weakEquivalence_iff r).2
    (simplicialGeometricWeakEquivalences_of_homotopyInverse he)
  have hr : (monomorphisms SSet.{u}).rlp r :=
    (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration r).2
      ((weakEquivalence_iff r).1 inferInstance)
  let Q := (⊥_ SSet.{u})
  let k : Q ⟶ P := initial.to _
  let : Mono k := inferInstanceAs (Mono (initial.to P))
  have ht : CommSq (initial.to _) k r s := ⟨initial.hom_ext _ _⟩
  obtain ⟨t⟩ := ((hr k inferInstance).sq_hasLift ht).exists_lift
  let f := sectionSpaceHomEquiv p b P t.l
  let e (D : SSet.{u}) : D ⟶ D ⊗ P := lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D)
  have hv : i ▷ P ≫ f.val = fst A P ≫ a := by
    rw [← sectionSpaceHomEquiv_comp_restriction, t.fac_right, Equiv.apply_symm_apply]
  have hn : i ≫ e B = e A ≫ i ▷ P := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [e]
    · apply stdSimplex.isTerminalObj₀.hom_ext
  refine CommSq.HasLift.mk' ⟨e B ≫ f.val, ?_, ?_⟩
  · rw [← Category.assoc, hn, Category.assoc, hv, ← Category.assoc]
    simp [e]
  · rw [Category.assoc, f.property, ← Category.assoc]
    simp [e]

/-- A left fibration is a Kan fibration if, on each standard simplex of its
base, it is covariantly equivalent to a Kan fibration. -/
private theorem fibration_of_simplex_models {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : leftFibrations p)
    (model : ∀ (n : ℕ) (b : (Δ[n] : SSet.{u}) ⟶ Y),
      ∃ (Z : SSet.{u}) (q : Z ⟶ (Δ[n] : SSet.{u})), Fibration q ∧
        LeftFibrationCovariantZigzag (Over.mk (pullback.snd p b)) (Over.mk q)) :
    Fibration p := by
  apply (KanModelStructure.fibration_iff_horn p).2
  intro n i
  constructor
  intro a b sq
  obtain ⟨Z, q, hq, h⟩ := model _ b
  let : Fibration q := hq
  apply hasLift_of_sectionRestriction hp sq
  apply (sectionRestriction_iff_baseChange hp b _).2
  apply (h.sectionRestriction_iff (𝟙 _) _).2
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction _ q (𝟙 _))
  exact sectionRestriction_of_anodyne (SSet.anodyneExtensions.horn_ι i) _

variable {C : Type u} [SmallCategory C]

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_relativeNerveArrowFiber (F : C ⥤ Arrow SSet.{u}) (a : C) :
    IsPullback (relativeNerveArrowFiber F a).left (F.obj a).hom
      (relativeNerveArrow F).hom (relativeNerveArrowFiber F a).right := by
  let h := isPullback_relativeNerveFiber (F ⋙ Arrow.leftFunc) a
  let k := isPullback_relativeNerveFiber (F ⋙ Arrow.rightFunc) a
  apply IsPullback.of_bot (v₂₁ := stdSimplex.isTerminalObj₀.from _) (v₂₂ := relativeNerveProjection _)
    (h₃₁ := SSet.const (nerveEquiv.symm a))
  · change IsPullback (relativeNerveFiberInclusion (F ⋙ Arrow.leftFunc) a)
      ((F.obj a).hom ≫ stdSimplex.isTerminalObj₀.from _)
      (relativeNerveMap (Functor.whiskerLeft F Arrow.leftToRight) ≫
        relativeNerveProjection (F ⋙ Arrow.rightFunc)) _
    rw [relativeNerveMap_projection]
    rw [stdSimplex.isTerminalObj₀.hom_ext ((F.obj a).hom ≫ stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from (F.obj a).left)]
    exact h
  · exact Arrow.w (relativeNerveArrowFiber F a)
  · exact k

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_relativeNerveArrowReindex {D : Type u} [SmallCategory D]
    (Q : D ⥤ C) (F : C ⥤ Arrow SSet.{u}) :
    IsPullback (relativeNerveArrowReindex Q F).left (relativeNerveArrow (Q ⋙ F)).hom
      (relativeNerveArrow F).hom (relativeNerveArrowReindex Q F).right := by
  apply IsPullback.of_bot (v₂₁ := relativeNerveProjection (Q ⋙ F ⋙ Arrow.rightFunc))
    (v₂₂ := relativeNerveProjection (F ⋙ Arrow.rightFunc)) (h₃₁ := nerveMap Q)
  · exact isPullback_relativeNerveReindex Q (F ⋙ Arrow.leftFunc)
  · exact Arrow.w (relativeNerveArrowReindex Q F)
  · exact isPullback_relativeNerveReindex Q (F ⋙ Arrow.rightFunc)

private theorem leftFibrations_of_fibration {X Y : SSet.{u}} {p : X ⟶ Y} (hp : Fibration p) :
    leftFibrations p :=
  (isLeftFibration_iff_leftFibrations p).1 (fun n i _ ↦ (KanModelStructure.fibration_iff_horn p).1 hp n i)

private theorem weakEquivalence_on_fibres_of_gap
    {P Q T : Arrow SSet.{u}} (a : P ⟶ Q) (g : Q ⟶ T)
    (ha : IsPullback a.left P.hom Q.hom a.right)
    [Fibration P.hom] [Fibration T.hom]
    (h : IsKanHomotopyCartesian (a ≫ g)) (v : (Δ[0] : SSet.{u}) ⟶ P.right) :
    let G : Over.mk Q.hom ⟶ Over.mk (pullback.snd T.hom g.right) :=
      Over.homMk (arrowGap g (𝟙 _) (Category.id_comp _)) (arrowGap_snd g _ _)
    WeakEquivalence (((Over.pullback (v ≫ a.right)).map G).left) := by
  let k := arrowGap g (𝟙 _) (Category.id_comp _)
  let k' := arrowGap (a ≫ g) (𝟙 _) (Category.id_comp _)
  let G : Over.mk Q.hom ⟶ Over.mk (pullback.snd T.hom g.right) := Over.homMk k (arrowGap_snd g _ _)
  let G' : Over.mk P.hom ⟶ Over.mk (pullback.snd T.hom (a.right ≫ g.right)) :=
    Over.homMk k' (arrowGap_snd (a ≫ g) _ _)
  let E := (IsPullback.of_hasPullback (pullback.snd T.hom g.right) a.right).paste_horiz
    (IsPullback.of_hasPullback T.hom g.right)
  let e := E.isoPullback
  let s := ha.isoPullback
  let P₀ : Over.mk P.hom ≅ (Over.pullback a.right).obj (Over.mk Q.hom) :=
    Over.isoMk s ha.isoPullback_hom_snd
  let P₁ : (Over.pullback a.right).obj (Over.mk (pullback.snd T.hom g.right)) ≅
      Over.mk (pullback.snd T.hom (a.right ≫ g.right)) :=
    Over.isoMk e E.isoPullback_hom_snd
  have hg : P₀.hom ≫ (Over.pullback a.right).map G ≫ P₁.hom = G' := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (s.hom ≫ ((Over.pullback a.right).map G).left ≫ e.hom) ≫ pullback.fst _ _ =
        k' ≫ pullback.fst _ _
      let m := ((Over.pullback a.right).map G).left
      have hm : m ≫ pullback.fst (pullback.snd T.hom g.right) a.right =
          pullback.fst Q.hom a.right ≫ k := pullback.lift_fst _ _ _
      rw [Category.assoc, Category.assoc, E.isoPullback_hom_fst, ← Category.assoc m, hm,
        Category.assoc, ← Category.assoc s.hom, ha.isoPullback_hom_fst]
      simp only [k, k', arrowGap_fst, Category.comp_id, Arrow.comp_left]
    · exact (Over.w (P₀.hom ≫ (Over.pullback a.right).map G ≫ P₁.hom)).trans (Over.w G').symm
  let : WeakEquivalence G' := (weakEquivalences_over_iff _ _).2
    ((isKanHomotopyCartesian_iff_gap (a ≫ g) (𝟙 _) (Category.id_comp _)).1 h)
  let : IsFibrant (Over.mk P.hom) := over_fibrant _
  let : Fibration (pullback.snd T.hom (a.right ≫ g.right)) := inferInstance
  let : IsFibrant (Over.mk (pullback.snd T.hom (a.right ≫ g.right))) := over_fibrant _
  have hw : WeakEquivalence ((Over.pullback v).map G') := pullback_weakEquivalence_of_fibrant v G'
  rw [← hg, Functor.map_comp, Functor.map_comp, weakEquivalence_precomp_iff,
    weakEquivalence_postcomp_iff] at hw
  have h' : WeakEquivalence ((Over.pullback (v ≫ a.right)).map G) := by
    let e := Over.pullbackComp v a.right
    change WeakEquivalence ((Over.pullback v).map ((Over.pullback a.right).map G)) at hw
    rw [← weakEquivalence_postcomp_iff _ (e.hom.app _), e.hom.naturality,
      weakEquivalence_precomp_iff]
    exact hw
  exact (weakEquivalences_over_iff _ _).1 h'

set_option backward.isDefEq.respectTransparency false in
private theorem relativeNerveArrowTerminal_comparison
    (F : C ⥤ Arrow SSet.{u}) (hF : ∀ c, Fibration (F.obj c).hom)
    (hCart : ∀ {a b : C} (f : a ⟶ b), IsKanHomotopyCartesian (F.map f))
    {t : C} (ht : IsTerminal t) :
    let A := relativeNerveArrow F
    let g := relativeNerveArrowTerminal F ht
    LeftFibrationCovariantZigzag (Over.mk A.hom) (Over.mk (pullback.snd (F.obj t).hom g.right)) := by
  let A := relativeNerveArrow F
  let g := relativeNerveArrowTerminal F ht
  let G : Over.mk A.hom ⟶ Over.mk (pullback.snd (F.obj t).hom g.right) :=
    Over.homMk (arrowGap g (𝟙 _) (Category.id_comp _)) (arrowGap_snd g _ _)
  have hA : leftFibrations A.hom := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_relativeNerveMap (Functor.whiskerLeft F Arrow.leftToRight) hF)
  let : Fibration (F.obj t).hom := hF t
  have hB : leftFibrations (pullback.snd (F.obj t).hom g.right) :=
    leftFibrations_of_fibration inferInstance
  apply LeftFibrationCovariantZigzag.of_vertexFibres G hA hB
  intro v
  let b := SSet.yonedaEquiv (v ≫ relativeNerveProjection (F ⋙ Arrow.rightFunc))
  let x := nerveEquiv b
  let S := isPullback_relativeNerveFiber (F ⋙ Arrow.rightFunc) x
  have hEq : v ≫ relativeNerveProjection (F ⋙ Arrow.rightFunc) =
      SSet.const (nerveEquiv.symm x) := by
    apply SSet.yonedaEquiv.injective
    change b = _
    rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_const]
  let v' := S.lift v (𝟙 _) (hEq.trans (Category.id_comp _).symm)
  have hw : v' ≫ (relativeNerveArrowFiber F x).right = v := S.lift_fst _ _ _
  let : Fibration (F.obj x).hom := hF x
  have hW : WeakEquivalence (((Over.pullback v).map G).left) := by
    rw [← hw]
    exact weakEquivalence_on_fibres_of_gap (relativeNerveArrowFiber F x) g
      (isPullback_relativeNerveArrowFiber F x) (by rw [relativeNerveArrowFiber_terminal]; exact hCart _) v'
  exact (weakEquivalence_iff _).1 hW

set_option backward.isDefEq.respectTransparency false in
private theorem fibration_relativeNerveArrow_of_cartesian
    (F : C ⥤ Arrow SSet.{u}) (hF : ∀ c, Fibration (F.obj c).hom)
    (hCart : ∀ {a b : C} (f : a ⟶ b), IsKanHomotopyCartesian (F.map f)) :
    Fibration (relativeNerveArrow F).hom := by
  let A := relativeNerveArrow F
  have hA : leftFibrations A.hom := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_relativeNerveMap (Functor.whiskerLeft F Arrow.leftToRight) hF)
  apply fibration_of_simplex_models hA
  intro n b
  let Q := liftOrdinalChain (b ≫ relativeNerveProjection (F ⋙ Arrow.rightFunc))
  let D := Q ⋙ F
  let r := relativeNerveArrowReindex Q F
  let S := isPullback_relativeNerveReindex Q (F ⋙ Arrow.rightFunc)
  let a := S.lift b (stdSimplex.isoNerve n).hom (liftOrdinalChain_nerve _).symm
  have ha : a ≫ r.right = b := S.lift_fst _ _ _
  let t := terminalOrdinalVertex.{u} n
  let ht := terminalOrdinalVertex_isTerminal.{u} n
  let g := relativeNerveArrowTerminal D ht
  let q := pullback.snd (D.obj t).hom g.right
  let : Fibration (D.obj t).hom := hF _
  let : Fibration q := inferInstance
  refine ⟨pullback q a, pullback.snd q a, inferInstance, ?_⟩
  have h := compactPullbackZigzag
    (relativeNerveArrowTerminal_comparison D (fun c ↦ hF (Q.obj c)) (fun f ↦ hCart (Q.map f)) ht) a
  let sq := (IsPullback.of_hasPullback (relativeNerveArrow D).hom a).paste_horiz
    (isPullback_relativeNerveArrowReindex Q F)
  let sq' : IsPullback (pullback.fst (relativeNerveArrow D).hom a ≫ r.left)
      (pullback.snd (relativeNerveArrow D).hom a) A.hom b := ha ▸ sq
  let iso : (Over.pullback a).obj (Over.mk (relativeNerveArrow D).hom) ≅
      Over.mk (pullback.snd A.hom b) := Over.isoMk sq'.isoPullback sq'.isoPullback_hom_snd
  exact Relation.EqvGen.trans _ _ _
    (LeftFibrationCovariantZigzag.of_iso iso.symm
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isLeftFibration_iff_leftFibrations _).1
          (isLeftFibration_relativeNerveMap (Functor.whiskerLeft D Arrow.leftToRight)
            (fun c ↦ hF (Q.obj c)))))) h

/-- The geometric realization of a Cartesian diagram of Kan fibrations has
homotopy Cartesian inclusions from each original term. -/
theorem isKanHomotopyCartesian_relativeNerveArrowFiber
    (F : C ⥤ Arrow SSet.{u}) (hF : ∀ c, Fibration (F.obj c).hom)
    (hCart : ∀ {a b : C} (f : a ⟶ b), IsKanHomotopyCartesian (F.map f)) (a : C) :
    IsKanHomotopyCartesian (relativeNerveArrowFiber F a) := by
  let : Fibration (relativeNerveArrow F).hom := fibration_relativeNerveArrow_of_cartesian F hF hCart
  exact isKanHomotopyCartesian_of_isPullback _ (isPullback_relativeNerveArrowFiber F a)

private theorem relativeNerveMap_fiberInclusion {P Q : C ⥤ SSet.{u}} (η : P ⟶ Q) (a : C) :
    relativeNerveFiberInclusion P a ≫ relativeNerveMap η =
      η.app a ≫ relativeNerveFiberInclusion Q a := by
  ext d x
  refine Simplex.ext_value rfl (fun j ↦ heq_of_eq ?_)
  change (_ ≫ SSet.yonedaEquiv.symm x) ≫ η.app a =
    _ ≫ SSet.yonedaEquiv.symm ((η.app a).app d x)
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem weakEquivalence_relativeNerveMap {P Q : C ⥤ SSet.{u}}
    (η : P ⟶ Q) (hP : ∀ x, (P.obj x).KanComplex) (hQ : ∀ x, (Q.obj x).KanComplex)
    (hη : ∀ x, WeakEquivalence (η.app x)) :
    WeakEquivalence (relativeNerveMap η) := by
  let p := relativeNerveProjection P
  let q := relativeNerveProjection Q
  let f : Over.mk p ⟶ Over.mk q := Over.homMk (relativeNerveMap η) (relativeNerveMap_projection η)
  have hp := leftFibrations_relativeNerveProjection P hP
  have hq := leftFibrations_relativeNerveProjection Q hQ
  have hv : covariantHEquivalences (nerve C) f := by
    refine (covariantHEquivalences_iff_geometric_vertexFibres f hp hq).2 fun v ↦ ?_
    suffices hv : ∀ a : C, simplicialGeometricWeakEquivalences
        (((Over.pullback (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ _)).map f).left) by
      let a := nerveEquiv (SSet.yonedaEquiv v)
      have ha : v = SSet.const (nerveEquiv.symm a) := SSet.yonedaEquiv.injective
        (by rw [SSet.yonedaEquiv_const, Equiv.symm_apply_apply])
      rw [ha]
      exact hv a
    intro a
    let v₀ : (Δ[0] : SSet.{u}) ⟶ nerve C := SSet.const (nerveEquiv.symm a)
    let eP := relativeNerveFiberIso P a
    let eQ := relativeNerveFiberIso Q a
    let m := ((Over.pullback v₀).map f).left
    have hm : m ≫ pullback.fst q v₀ = pullback.fst p v₀ ≫ relativeNerveMap η :=
      pullback.lift_fst _ _ _
    have he : eP.inv ≫ m = η.app a ≫ eQ.inv := by
      apply pullback.hom_ext
      · change (eP.inv ≫ m) ≫ pullback.fst q v₀ = (η.app a ≫ eQ.inv) ≫ pullback.fst q v₀
        have hP' : eP.inv ≫ pullback.fst p v₀ = relativeNerveFiberInclusion P a :=
          (isPullback_relativeNerveFiber P a).isoPullback_hom_fst
        have hQ' : eQ.inv ≫ pullback.fst q v₀ = relativeNerveFiberInclusion Q a :=
          (isPullback_relativeNerveFiber Q a).isoPullback_hom_fst
        calc
          _ = (eP.inv ≫ pullback.fst p v₀) ≫ relativeNerveMap η := by
            rw [Category.assoc, hm, Category.assoc]
          _ = η.app a ≫ (eQ.inv ≫ pullback.fst q v₀) := by
            rw [hP', hQ', relativeNerveMap_fiberInclusion]
          _ = _ := (Category.assoc _ _ _).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let W := simplicialGeometricWeakEquivalences.{u}
    exact (W.cancel_left_of_respectsIso eP.inv _).1
      (he.symm ▸ (W.cancel_right_of_respectsIso _ eQ.inv).2 ((weakEquivalence_iff _).1 (hη a)))
  have hg := simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences f hp hq hv
    (𝟙 (nerve C))
  let e : Over.pullback (𝟙 (nerve C)) ≅ 𝟭 (Over (nerve C)) := Over.pullbackId
  have he := congrArg Over.Hom.left (e.hom.naturality f)
  change ((Over.pullback (𝟙 (nerve C))).map f).left ≫ (e.hom.app (Over.mk q)).left =
    (e.hom.app (Over.mk p)).left ≫ relativeNerveMap η at he
  let W := simplicialGeometricWeakEquivalences.{u}
  apply (weakEquivalence_iff _).2
  exact (W.cancel_left_of_respectsIso (e.hom.app _).left _).1
    (he ▸ (W.cancel_right_of_respectsIso _ (e.hom.app (Over.mk q)).left).2 hg)

set_option backward.isDefEq.respectTransparency false in
/-- Geometric realization of a Cartesian diagram of arrows of Kan complexes
has homotopy Cartesian inclusions from the original terms, with arbitrary
structure maps. -/
theorem isKanHomotopyCartesian_relativeNerveArrowFiber_of_kan
    (F : C ⥤ Arrow SSet.{u}) (hL : ∀ c, (F.obj c).left.KanComplex)
    (hR : ∀ c, (F.obj c).right.KanComplex)
    (hCart : ∀ {a b : C} (f : a ⟶ b), IsKanHomotopyCartesian (F.map f)) (a : C) :
    IsKanHomotopyCartesian (relativeNerveArrowFiber F a) := by
  let η := Functor.whiskerLeft F Arrow.leftToRight
  let := projectiveKanQuillenModelCategory C
  let R := MorphismProperty.factorizationData (trivialCofibrations (C ⥤ SSet.{u}))
    (fibrations (C ⥤ SSet.{u})) η
  have hP (c : C) : Fibration (R.p.app c) := by
    have h := (congrArg (fun W ↦ W R.p)
      (projectiveKanQuillenModelCategory_fibrations_eq_hornRlp C)).mp R.hp
    exact (SSet.modelCategoryQuillen.fibration_iff _).2 (h c)
  have hW (c : C) : WeakEquivalence (R.i.app c) := by
    have h := (congrArg (fun W ↦ W R.i)
      (projectiveKanQuillenModelCategory_geometricWeakEquivalences C)).mp R.hi.2
    exact (weakEquivalence_iff _).2 (h c)
  let H : C ⥤ Arrow SSet.{u} :=
    { obj := fun c ↦ Arrow.mk (R.p.app c)
      map := fun f ↦ Arrow.homMk (R.Z.map f) ((F ⋙ Arrow.rightFunc).map f)
        (R.p.naturality f)
      map_id := fun c ↦ Arrow.hom_ext _ _ (R.Z.map_id c) ((F ⋙ Arrow.rightFunc).map_id c)
      map_comp := fun f g ↦ Arrow.hom_ext _ _ (R.Z.map_comp f g) ((F ⋙ Arrow.rightFunc).map_comp f g) }
  let j (c : C) : F.obj c ⟶ H.obj c := Arrow.homMk (R.i.app c) (𝟙 _)
    (by rw [Category.comp_id]; exact NatTrans.congr_app R.fac c)
  have hNat {c d : C} (f : c ⟶ d) : F.map f ≫ j d = j c ≫ H.map f := by
    apply Arrow.hom_ext
    · exact R.i.naturality f
    · simp [j, H]
  have hH {c d : C} (f : c ⟶ d) : IsKanHomotopyCartesian (H.map f) := by
    let : WeakEquivalence (j c).left := hW c
    let : WeakEquivalence (j d).left := hW d
    let : IsIso (j c).right := inferInstanceAs (IsIso (𝟙 _))
    let : IsIso (j d).right := inferInstanceAs (IsIso (𝟙 _))
    rw [isKanHomotopyCartesian_iff_precomp_weakEquivalence KanModelStructure.rightProper (j c),
      ← hNat f, ← isKanHomotopyCartesian_iff_postcomp_weakEquivalence KanModelStructure.rightProper]
    exact hCart f
  have hK (c : C) : (R.Z.obj c).KanComplex := by
    let : Fibration (R.p.app c) := hP c
    let : IsFibrant ((F ⋙ Arrow.rightFunc).obj c) := hR c
    exact isFibrant_of_fibration (R.p.app c)
  let J : relativeNerveArrow F ⟶ relativeNerveArrow H :=
    Arrow.homMk (relativeNerveMap R.i) (𝟙 _) (by
      change relativeNerveMap R.i ≫ relativeNerveMap R.p = relativeNerveMap η ≫ 𝟙 _
      rw [← relativeNerveMap_comp, R.fac, Category.comp_id])
  have hw : relativeNerveArrowFiber F a ≫ J = j a ≫ relativeNerveArrowFiber H a := by
    apply Arrow.hom_ext
    · exact relativeNerveMap_fiberInclusion R.i a
    · change relativeNerveFiberInclusion (F ⋙ Arrow.rightFunc) a ≫ 𝟙 _ =
        𝟙 _ ≫ relativeNerveFiberInclusion (F ⋙ Arrow.rightFunc) a
      rw [Category.comp_id, Category.id_comp]
  let : WeakEquivalence J.left := weakEquivalence_relativeNerveMap R.i hL hK hW
  let : IsIso J.right := inferInstanceAs (IsIso (𝟙 _))
  let : WeakEquivalence (j a).left := hW a
  let : IsIso (j a).right := inferInstanceAs (IsIso (𝟙 _))
  rw [isKanHomotopyCartesian_iff_postcomp_weakEquivalence KanModelStructure.rightProper _ J, hw,
    ← isKanHomotopyCartesian_iff_precomp_weakEquivalence KanModelStructure.rightProper]
  exact isKanHomotopyCartesian_relativeNerveArrowFiber H hP hH a

/-- If both endpoint cocones realize their diagrams and all the original
transition squares are homotopy Cartesian, each specified cocone leg is
homotopy Cartesian. -/
theorem isKanHomotopyCartesian_relativeNerveCocone {F : C ⥤ Arrow SSet.{u}}
    (c : Cocone F) (hL : ∀ x, (F.obj x).left.KanComplex) (hR : ∀ x, (F.obj x).right.KanComplex)
    (hCart : ∀ {a b : C} (f : a ⟶ b), IsKanHomotopyCartesian (F.map f))
    (h₀ : WeakEquivalence (relativeNerveArrowCocone c).left)
    (h₁ : WeakEquivalence (relativeNerveArrowCocone c).right) (a : C) :
    IsKanHomotopyCartesian (c.ι.app a) := by
  let k := relativeNerveArrowCocone c
  have hw : relativeNerveArrowFiber F a ≫ k = c.ι.app a := by
    apply Arrow.hom_ext
    · exact relativeNerveFiberInclusion_coconeMap (Arrow.leftFunc.mapCocone c).ι a
    · exact relativeNerveFiberInclusion_coconeMap (Arrow.rightFunc.mapCocone c).ι a
  rw [← hw, ← isKanHomotopyCartesian_iff_postcomp_weakEquivalence KanModelStructure.rightProper]
  exact isKanHomotopyCartesian_relativeNerveArrowFiber_of_kan F hL hR hCart a

end
end HigherToposTheory.RelativeNerve
