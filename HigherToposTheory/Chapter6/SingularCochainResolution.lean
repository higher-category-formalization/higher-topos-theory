module

public import HigherToposTheory.Chapter6.SingularCochainLocalContraction
public import Mathlib.Algebra.Homology.QuasiIso

import all HigherToposTheory.Chapter6.SingularCochainLocalContraction
import all HigherToposTheory.Chapter6.SingularCochainSheaf
import all HigherToposTheory.Chapter6.SingularCochainStalk
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Stalk exactness of the singular cochain augmentation

A cocycle germ has a cocycle representative on a smaller open. In degree
zero a local contraction further makes this representative constant. A
constant germ is distinguished by evaluation at the original point.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.SingularCochainSheaf

private def singularVertex {X : TopCat.{u}} (x : X) : (TopCat.toSSet.obj X) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv X (op ⦋0⦌)).symm (ContinuousMap.const _ x)

private theorem isIso_augmentZeroPoint : IsIso (augmentZero point.{u}) := by
  let S := TopCat.toSSet.obj point.{u}
  let a := singularVertex (X := point.{u}) PUnit.unit
  have ea (b : S _⦋0⦌) : b = a := by
    apply (TopCat.toSSetObjEquiv point (op ⦋0⦌)).injective
    ext
  have : IsIso (chainAugment S) := by
    refine ⟨S.ιChainComplex a, ?_, vertex_chainAugment S a⟩
    apply SSet.chainComplex_hom_ext
    intro b
    rw [ea b, vertex_chainAugment_assoc, Category.comp_id]
  change IsIso (scalarHomIso.{u}.hom ≫ (preadditiveYoneda.obj integers.{u}).map (chainAugment S).op)
  infer_instance

private theorem cochainZero_pullback_eq_of_homotopy {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (c : (cochainFunctor.obj (op Y)).X 0)
    (hc : (cochainFunctor.obj (op Y)).d 0 1 c = 0) :
    (cochainFunctor.map f.op).f 0 c = (cochainFunctor.map g.op).f 0 c := by
  let H' : Homotopy (cochainFunctor.map f.op) (cochainFunctor.map g.op) :=
    (preadditiveYoneda.obj integers.{u}).mapHomotopy
      (H.singularChainComplexFunctorObjMap integers.{u}).op
  have h := H'.comm 0
  rw [prevD_eq_zero _ _ (by decide), add_zero,
    dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl)] at h
  change (cochainFunctor.map f.op).f 0 =
    (cochainFunctor.obj (op Y)).d 0 1 ≫ H'.hom 1 0 + (cochainFunctor.map g.op).f 0 at h
  rw [h]
  simp [hc]

private theorem cochainZero_local_constant {X : TopCat.{u}} (hX : LocallyContractibleSpace X)
    {x : X} {U : Opens X} (hx : x ∈ U)
    (c : (cochainFunctor.obj (op ((Opens.toTopCat X).obj U))).X 0)
    (hc : (cochainFunctor.obj (op ((Opens.toTopCat X).obj U))).d 0 1 c = 0) :
    ∃ (V : Opens X) (_ : x ∈ V) (i : V ⟶ U) (a : integers.{u}),
      (cochainFunctor.map ((Opens.toTopCat X).map i).op).f 0 c =
        augmentZero ((Opens.toTopCat X).obj V) a := by
  obtain ⟨V, hxV, i, ⟨H⟩⟩ := exists_open_contraction hX U hx
  let e : point.{u} ⟶ (Opens.toTopCat X).obj U := fromPoint ⟨x, hx⟩
  let p := toPoint ((Opens.toTopCat X).obj V)
  have := isIso_augmentZeroPoint.{u}
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (augmentZero point.{u})).2
    ((cochainFunctor.map e.op).f 0 c)
  refine ⟨V, hxV, i, a, (cochainZero_pullback_eq_of_homotopy H c hc).trans ?_⟩
  change (cochainFunctor.map (p ≫ e).op).f 0 c = _
  rw [op_comp, Functor.map_comp, comp_f, ConcreteCategory.comp_apply, ← ha,
    ← ConcreteCategory.comp_apply, augmentZero_naturality]

private def presheafAugmentSequence (X : TopCat.{u}) : ShortComplex (X.Presheaf AddCommGrpCat.{u}) :=
  ShortComplex.mk (presheafAugmentZero X) ((presheafComplex X).d 0 1)
    (presheafAugmentZero_cocycle X)

private theorem presheafAugmentStalk_exact {X : TopCat.{u}} (hX : LocallyContractibleSpace X)
    (x : X) : ((presheafAugmentSequence X).map (abelianStalk x)).Exact := by
  rw [ShortComplex.ab_exact_iff_ker_le_range]
  let P := (presheafComplex X).X 0
  let Q := (presheafComplex X).X 1
  let A := constantIntegerPresheaf X
  let d := (presheafComplex X).d 0 1
  let a := presheafAugmentZero X
  change ∀ z : P.stalk x, (abelianStalk x).map d z = 0 →
    ∃ t : A.stalk x, (abelianStalk x).map a t = z
  intro z hz
  obtain ⟨U, hxU, c, rfl⟩ := P.exists_germ_eq z
  have h : Q.germ U x hxU (d.app (op U) c) = Q.germ U x hxU 0 := by
    rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply, hz, map_zero]
    rfl
  obtain ⟨W, hxW, i, j, hi⟩ := Q.germ_eq x hxU hxU _ _ h
  have hw : d.app (op W) (P.map i.op c) = 0 := by
    have hn : P.map i.op ≫ d.app (op W) = d.app (op U) ≫ Q.map i.op := d.naturality i.op
    rw [← ConcreteCategory.comp_apply, hn, ConcreteCategory.comp_apply, hi, map_zero]
  obtain ⟨V, hxV, v, b, hb⟩ := cochainZero_local_constant hX hxW (P.map i.op c) hw
  refine ⟨A.germ V x hxV b, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  change P.germ V x hxV (augmentZero ((Opens.toTopCat X).obj V) b) = _
  rw [← hb]
  exact (P.germ_res_apply v x hxV _).trans (P.germ_res_apply i x hxW _)

private theorem presheafAugmentStalk_mono {X : TopCat.{u}} (x : X) :
    Mono ((presheafAugmentSequence X).map (abelianStalk x)).f := by
  rw [AddCommGrpCat.mono_iff_injective]
  let A := constantIntegerPresheaf X
  let P := (presheafComplex X).X 0
  let a := presheafAugmentZero X
  change Function.Injective ((abelianStalk x).map a)
  intro z t h
  obtain ⟨U, hxU, b, rfl⟩ := A.exists_germ_eq z
  obtain ⟨V, hxV, c, rfl⟩ := A.exists_germ_eq t
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply] at h
  obtain ⟨W, hxW, i, j, hW⟩ := P.germ_eq x hxU hxV _ _ h
  change (cochainFunctor.map ((Opens.toTopCat X).map i).op).f 0
      (augmentZero ((Opens.toTopCat X).obj U) b) =
    (cochainFunctor.map ((Opens.toTopCat X).map j).op).f 0
      (augmentZero ((Opens.toTopCat X).obj V) c) at hW
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    augmentZero_naturality, augmentZero_naturality] at hW
  let Z := (Opens.toTopCat X).obj W
  let w := singularVertex (X := Z) ⟨x, hxW⟩
  have hb := congrArg (fun (g : (cochainFunctor.obj (op Z)).X 0) ↦
    (((TopCat.toSSet.obj Z).ιChainComplex w ≫ g) (ULift.up 1))) hW
  rw [augmentZero_vertex, augmentZero_vertex] at hb
  rw [← A.germ_res_apply i x hxW b, ← A.germ_res_apply j x hxW c]
  exact congrArg (A.germ W x hxW) hb

/-- The map on stalk complexes induced by the actual augmentation. -/
def sheafCochainStalkAugmentation {X : TopCat.{u}} (x : X) :
    ((sheafStalk x).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((CochainComplex.single₀ _).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj integers.{u})) ⟶
    sheafCochainStalkComplex x :=
  ((sheafStalk x).mapHomologicalComplex (ComplexShape.up ℕ)).map (sheafAugmentation X)

private theorem isIso_homologyMap_zero_of_exact {A K : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : A ⟶ K) (hA : IsZero (A.X 1)) (hf : f.f 0 ≫ K.d 0 1 = 0)
    (h : (ShortComplex.mk (f.f 0) (K.d 0 1) hf).Exact) (hm : Mono (f.f 0)) :
    IsIso (homologyMap f 0) := by
  have : IsIso (A.iCycles 0) := A.isIso_iCycles 0 1 (CochainComplex.next ℕ 0) (hA.eq_of_tgt _ _)
  have : Mono (cyclesMap f 0) := by
    have : Mono (cyclesMap f 0 ≫ K.iCycles 0) := by rw [cyclesMap_i]; infer_instance
    exact mono_of_mono _ (K.iCycles 0)
  have : Epi (cyclesMap f 0) := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro z
    have hz : K.d 0 1 (K.iCycles 0 z) = 0 := by
      rw [← ConcreteCategory.comp_apply, iCycles_d]
      rfl
    obtain ⟨a, ha⟩ := ShortComplex.ab_exact_iff_ker_le_range.mp h hz
    obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso (A.iCycles 0)).2 a
    refine ⟨b, (AddCommGrpCat.mono_iff_injective (K.iCycles 0)).mp inferInstance ?_⟩
    rw [← ConcreteCategory.comp_apply, cyclesMap_i, ConcreteCategory.comp_apply, hb]
    exact ha
  have : IsIso (cyclesMap f 0) := isIso_of_mono_of_epi _
  have : IsIso (A.homologyπ 0 ≫ homologyMap f 0) := by rw [homologyπ_naturality]; infer_instance
  exact IsIso.of_isIso_comp_left (A.homologyπ 0) _

set_option maxHeartbeats 600000 in
/-- On every stalk of a locally contractible space the augmentation from
the ordinary constant integer sheaf is a quasi-isomorphism. -/
theorem quasiIso_sheafCochainStalkAugmentation {X : TopCat.{u}}
    (hX : LocallyContractibleSpace X) (x : X) :
    QuasiIso (sheafCochainStalkAugmentation x) := by
  let F := sheafStalk x
  let A := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
    ((CochainComplex.single₀ _).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj integers.{u}))
  let f : A ⟶ sheafCochainStalkComplex x := sheafCochainStalkAugmentation x
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hk : k = 0
  · subst k
    let S := presheafAugmentSequence X
    let G := toIntegerSheaf X ⋙ F
    have : G.PreservesZeroMorphisms := {
      map_zero := fun A B ↦ by rw [Functor.comp_map, Functor.map_zero, Functor.map_zero] }
    let T := S.map G
    let e := stalkToSheafIso x
    let eS : S.map (abelianStalk x) ≅ T :=
      ShortComplex.isoMk (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
        (e.hom.naturality S.f).symm (e.hom.naturality S.g).symm
    have ht := (ShortComplex.exact_and_mono_f_iff_of_iso eS).mp
      ⟨presheafAugmentStalk_exact hX x, presheafAugmentStalk_mono x⟩
    let e₀ : A.X 0 ≅ T.X₁ := F.mapIso (singleObjXSelf (ComplexShape.up ℕ) 0
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj integers.{u}))
    have hf : f.f 0 = e₀.hom ≫ T.f := by
      change F.map ((sheafAugmentation X).f 0) = _
      unfold sheafAugmentation
      rw [mkHomFromSingle_f, Functor.map_comp]
      rfl
    have hA : IsZero (A.X 1) := by
      exact F.map_isZero (isZero_single_obj_X (ComplexShape.up ℕ) 0 _ 1 (by decide))
    have hfd : f.f 0 ≫ (sheafCochainStalkComplex x).d 0 1 = 0 := by
      have hzero : (e₀.hom ≫ T.f) ≫ T.g = 0 := by rw [Category.assoc, T.zero, comp_zero]
      exact (congrArg (fun a : A.X 0 ⟶ T.X₂ ↦ a ≫ T.g) hf).trans hzero
    let S' := ShortComplex.mk (f.f 0) ((sheafCochainStalkComplex x).d 0 1) hfd
    let eT : S' ≅ T := ShortComplex.isoMk e₀ (Iso.refl _) (Iso.refl _)
      (by change e₀.hom ≫ T.f = f.f 0 ≫ 𝟙 _; rw [Category.comp_id, hf])
      (by change 𝟙 _ ≫ T.g = T.g ≫ 𝟙 _; simp)
    have h := (ShortComplex.exact_and_mono_f_iff_of_iso eT).mpr ht
    exact isIso_homologyMap_zero_of_exact f hA hfd h.1 h.2
  · have hs : IsZero (A.X k) :=
      F.map_isZero (isZero_single_obj_X (ComplexShape.up ℕ) 0 _ k hk)
    exact ((ExactAt.of_isZero hs).isZero_homology).isIso
      (isZero_stalkSheafComplex_homology hX x k hk) _

private theorem quasiIso_of_stalk_quasiIso {X : TopCat.{u}} {K L : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℕ}
    (f : K ⟶ L) (h : ∀ x : X,
      QuasiIso (((sheafStalk x).mapHomologicalComplex (ComplexShape.up ℕ)).map f)) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap,
    TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  intro x
  let F := sheafStalk x
  have : F.PreservesHomology := by
    apply (F.exact_tfae.out 4 3).mp
    change PreservesFiniteLimits (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ abelianStalk x) ∧
      PreservesFiniteColimits (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ abelianStalk x)
    exact ⟨inferInstance, inferInstance⟩
  have hq := h x
  have hi := (quasiIsoAt_iff_isIso_homologyMap
    (((sheafStalk x).mapHomologicalComplex (ComplexShape.up ℕ)).map f) k).mp inferInstance
  change IsIso (F.map (homologyMap f k))
  let eK := (K.sc k).mapHomologyIso F
  let eL := (L.sc k).mapHomologyIso F
  have hh : homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) k ≫ eL.hom =
      eK.hom ≫ F.map (homologyMap f k) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ k).map f) F
  have : IsIso (eK.hom ≫ F.map (homologyMap f k)) := hh ▸ inferInstance
  exact IsIso.of_isIso_comp_left eK.hom _

/-- The sheafified integral singular cochain complex resolves the ordinary
constant integer sheaf on a locally contractible space. -/
theorem quasiIso_sheafAugmentation {X : TopCat.{u}} (hX : LocallyContractibleSpace X) :
    QuasiIso (sheafAugmentation X) :=
  quasiIso_of_stalk_quasiIso (sheafAugmentation X) (quasiIso_sheafCochainStalkAugmentation hX)

end HigherToposTheory.SingularCochainSheaf
