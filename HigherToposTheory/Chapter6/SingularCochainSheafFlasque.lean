module

public import HigherToposTheory.Chapter6.SingularCochainSheaf
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Sheaves.Flasque

import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Degreewise flasqueness of the singular cochain sheaves

The unnormalized singular chains are free on all singular simplices. A cochain
on a smaller open therefore extends degreewise by zero on simplices outside it.
On a regular paracompact open, the sheafification unit has a raw cochain
representative for every section. This gives degreewise flasqueness on
pseudometrizable spaces.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Simplicial Topology

universe u

namespace HigherToposTheory.SingularCochainSheaf

/-- The value of a singular cochain on the generator associated with a simplex. -/
def simplexValue {X : TopCat.{u}} {n : ℕ} (c : (cochainFunctor.obj (op X)).X n)
    (a : (TopCat.toSSet.obj X) _⦋n⦌) : integers.{u} :=
  ((TopCat.toSSet.obj X).ιChainComplex a ≫ c) (ULift.up 1)

/-- Freely extend an assignment on the singular simplices to a cochain. -/
def cochainOfValues {X : TopCat.{u}} {n : ℕ}
    (v : (TopCat.toSSet.obj X) _⦋n⦌ → integers.{u}) : (cochainFunctor.obj (op X)).X n :=
  Sigma.desc (fun a ↦ AddCommGrpCat.ofHom (uliftZMultiplesHom _ (v a)))

@[simp]
theorem simplexValue_cochainOfValues {X : TopCat.{u}} {n : ℕ}
    (v : (TopCat.toSSet.obj X) _⦋n⦌ → integers.{u}) (a : (TopCat.toSSet.obj X) _⦋n⦌) :
    simplexValue (cochainOfValues v) a = v a := by
  unfold simplexValue cochainOfValues
  rw [SSet.ιChainComplex, Sigma.ι_comp_desc]
  exact one_zsmul _

theorem cochain_ext {X : TopCat.{u}} {n : ℕ} {c d : (cochainFunctor.obj (op X)).X n}
    (h : ∀ a, simplexValue c a = simplexValue d a) : c = d := by
  apply SSet.chainComplex_hom_ext
  intro a
  exact (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective (h a)

@[simp]
theorem simplexValue_pullback {X Y : TopCat.{u}} {n : ℕ} (f : X ⟶ Y)
    (c : (cochainFunctor.obj (op Y)).X n) (a : (TopCat.toSSet.obj X) _⦋n⦌) :
    simplexValue ((cochainFunctor.map f.op).f n c) a =
      simplexValue c ((TopCat.toSSet.map f).app _ a) := by
  change (((TopCat.toSSet.obj X).ιChainComplex a ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) integers.{u}).f n ≫ c) (ULift.up 1)) = _
  erw [SSet.ι_chainComplexMap_f_assoc]
  rfl

/-- Choose a preimage simplex when it exists, and use zero otherwise. For an
inclusion this gives extension by zero in a single singular cochain degree. -/
def extendCochain {X Y : TopCat.{u}} {n : ℕ} (f : X ⟶ Y)
    (c : (cochainFunctor.obj (op X)).X n) : (cochainFunctor.obj (op Y)).X n := by
  classical
  exact cochainOfValues fun b ↦
    if h : ∃ a, (TopCat.toSSet.map f).app (op ⦋n⦌) a = b then
      simplexValue c h.choose
    else 0

theorem simplexValue_extendCochain_of_not_mem_range {X Y : TopCat.{u}} {n : ℕ} (f : X ⟶ Y)
    (c : (cochainFunctor.obj (op X)).X n) (b : (TopCat.toSSet.obj Y) _⦋n⦌)
    (h : b ∉ Set.range ((TopCat.toSSet.map f).app (op ⦋n⦌))) :
    simplexValue (extendCochain f c) b = 0 := by
  classical
  have hn : ¬ ∃ a, (TopCat.toSSet.map f).app (op ⦋n⦌) a = b := h
  rw [extendCochain, simplexValue_cochainOfValues, dite_eq_right hn]

theorem pullback_extendCochain {X Y : TopCat.{u}} {n : ℕ} (f : X ⟶ Y)
    (hf : Function.Injective ((TopCat.toSSet.map f).app (op ⦋n⦌)))
    (c : (cochainFunctor.obj (op X)).X n) :
    (cochainFunctor.map f.op).f n (extendCochain f c) = c := by
  classical
  apply cochain_ext
  intro a
  rw [simplexValue_pullback]
  unfold extendCochain
  rw [simplexValue_cochainOfValues]
  let h : ∃ b, (TopCat.toSSet.map f).app (op ⦋n⦌) b =
      (TopCat.toSSet.map f).app (op ⦋n⦌) a := ⟨a, rfl⟩
  rw [dite_eq_left h, hf h.choose_spec]

private theorem toSSet_app_injective {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ((TopCat.toSSet.map f).app (op ⦋n⦌)) := by
  intro a b h
  apply (X.toSSetObjEquiv _).injective
  ext t
  exact hf (congrArg (fun c ↦ Y.toSSetObjEquiv _ c t) h)

theorem presheafComplex_restrict_surjective (X : TopCat.{u}) (n : ℕ)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    Function.Surjective (((presheafComplex X).X n).map i) := by
  change Function.Surjective ((cochainFunctor.map ((Opens.toTopCat X).map i.unop).op).f n)
  intro c
  let f := (Opens.toTopCat X).map i.unop
  exact ⟨extendCochain f c, pullback_extendCochain f
    (toSSet_app_injective f (fun _ _ h ↦ Subtype.ext (congrArg (fun x : U.unop ↦ x.val) h)) n) c⟩

/-- The unit from raw degree-`n` cochains to sections of the degree-`n` sheaf. -/
abbrev sheafificationUnit (X : TopCat.{u}) (n : ℕ) :
    (presheafComplex X).X n ⟶ ((sheafComplex X).X n).obj :=
  toSheafify (Opens.grothendieckTopology X) ((presheafComplex X).X n)

private theorem exists_refinement_closure_subset {Y : Type u} [TopologicalSpace Y]
    [RegularSpace Y] [ParacompactSpace Y] (V : Y → Set Y) (ho : ∀ y, IsOpen (V y))
    (hy : ∀ y, y ∈ V y) :
    ∃ W : Y → Set Y, (∀ y, IsOpen (W y)) ∧ (⋃ y, W y) = Set.univ ∧
      LocallyFinite W ∧ ∀ y, closure (W y) ⊆ V y := by
  choose L hL hLV using fun y ↦ (hasBasis_opens_closure y).mem_iff.mp ((ho y).mem_nhds (hy y))
  obtain ⟨W, hW, hcover, hfin, hWL⟩ := precise_refinement L (fun y ↦ (hL y).2)
    (Set.iUnion_eq_univ_iff.mpr fun y ↦ ⟨y, (hL y).1⟩)
  exact ⟨W, hW, hcover, hfin, fun y ↦ (closure_mono (hWL y)).trans (hLV y)⟩

private theorem exists_local_lifts (X : TopCat.{u}) (n : ℕ) (U : Opens X)
    (s : ((sheafComplex X).X n).obj.obj (op U)) :
    ∃ (V : U → Opens X) (hV : ∀ i, V i ≤ U) (e : U → ((presheafComplex X).X n).obj (op U)),
      (∀ i : U, i.val ∈ V i) ∧
      ∀ i, ((sheafComplex X).X n).obj.map (homOfLE (hV i)).op
          ((sheafificationUnit X n).app (op U) (e i)) =
        ((sheafComplex X).X n).obj.map (homOfLE (hV i)).op s := by
  let η := sheafificationUnit X n
  have hη := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks η).mpr fun x ↦ by
    have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u}
        ((presheafComplex X).X n)
    exact (ConcreteCategory.bijective_of_isIso ((TopCat.Presheaf.stalkFunctor _ x).map η)).2
  choose V hV hlift using fun i : U ↦
    (TopCat.Presheaf.isLocallySurjective_iff η).mp hη U s i.val i.property
  choose c hc using fun i ↦ (hlift i).1
  choose e he using fun i ↦ presheafComplex_restrict_surjective X n (homOfLE (hV i)).op (c i)
  refine ⟨V, hV, e, fun i ↦ (hlift i).2, fun i ↦ ?_⟩
  rw [← ConcreteCategory.comp_apply, ← η.naturality, ConcreteCategory.comp_apply, he]
  exact hc i

private theorem simplexValue_restriction {X : TopCat.{u}} {n : ℕ} {U V : Opens X} (i : V ⟶ U)
    (c : ((presheafComplex X).X n).obj (op U))
    (a : (TopCat.toSSet.obj ((Opens.toTopCat X).obj V)) _⦋n⦌) :
    simplexValue (((presheafComplex X).X n).map i.op c) a =
      simplexValue c ((TopCat.toSSet.map ((Opens.toTopCat X).map i)).app _ a) :=
  simplexValue_pullback _ _ _

/-- Every section over a regular paracompact open has a single raw cochain
representative. The locally finite refinement argument follows Proposition 0.4
and its application to singular cochains in [Mustaţă’s notes](https://public.websites.umich.edu/mmustata/SingSheafcoho.pdf). -/
theorem sheafificationUnit_surjective (X : TopCat.{u}) (n : ℕ) (U : Opens X)
    [RegularSpace U] [ParacompactSpace U] :
    Function.Surjective ((sheafificationUnit X n).app (op U)) := by
  classical
  let P := (presheafComplex X).X n
  let Q : X.Presheaf AddCommGrpCat.{u} := ((sheafComplex X).X n).obj
  let η := sheafificationUnit X n
  intro s
  obtain ⟨V, hV, e, hmem, hlift⟩ := exists_local_lifts X n U s
  obtain ⟨W, hWo, hWcover, hWfin, hWV⟩ :=
    exists_refinement_closure_subset (fun i ↦ Subtype.val ⁻¹' (V i : Set X))
      (fun i ↦ (V i).isOpen.preimage continuous_subtype_val) hmem
  have hgerm (y i : U) (hy : y.val ∈ V i) :
      Q.germ U y.val y.property (η.app (op U) (e i)) = Q.germ U y.val y.property s :=
    Q.germ_ext (V i) hy (homOfLE (hV i)) (homOfLE (hV i)) (hlift i)
  -- Give each simplex contained in a refinement member the value of that lift.
  let c : P.obj (op U) := cochainOfValues fun a ↦
    let aMap := ((Opens.toTopCat X).obj U).toSSetObjEquiv (op ⦋n⦌) a
    if h : ∃ i, Set.range aMap ⊆ W i then
      simplexValue (e h.choose) a
    else 0
  refine ⟨c, TopCat.Presheaf.section_ext ((sheafComplex X).X n) U _ _ fun x hx ↦ ?_⟩
  let y : U := ⟨x, hx⟩
  obtain ⟨j, hj⟩ := Set.iUnion_eq_univ_iff.mp hWcover y
  let J := {i : U // y ∈ closure (W i)}
  let : Finite J := (hWfin.closure.point_finite y).to_subtype
  have heq (i : J) : P.germ U x hx (e i) = P.germ U x hx (e j) := by
    have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
    apply (ConcreteCategory.bijective_of_isIso ((TopCat.Presheaf.stalkFunctor _ x).map η)).1
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply,
      hgerm y i (hWV i i.property), hgerm y j (hWV j (subset_closure hj))]
  choose N hNy Nle Nle' hN using fun i : J ↦ P.germ_eq x hx hx (e i) (e j) (heq i)
  -- Shrink away from the closures missing y and intersect the finitely many
  -- neighborhoods on which the other lifts agree with the lift from W j.
  let good : Set U := ⋂ i : J, Subtype.val ⁻¹' (N i : Set X)
  let away : Set U := ⋂ (i) (_ : y ∉ closure (W i)), (closure (W i))ᶜ
  have hgood : good ∈ 𝓝 y := Filter.iInter_mem.mpr fun i ↦
    ((N i).isOpen.preimage continuous_subtype_val).mem_nhds (hNy i)
  have haway : away ∈ 𝓝 y := hWfin.closure.iInter_compl_mem_nhds (fun _ ↦ isClosed_closure) y
  obtain ⟨T, hT, hTo, hTy⟩ := mem_nhds_iff.mp
    (Filter.inter_mem ((hWo j).mem_nhds hj) (Filter.inter_mem hgood haway))
  let B : Opens X := ⟨Subtype.val '' T, U.isOpen.isOpenMap_subtype_val T hTo⟩
  let k : B ⟶ U := homOfLE (by
    rintro _ ⟨z, _, rfl⟩
    exact z.property)
  have hBx : x ∈ B := ⟨y, hTy, rfl⟩
  have eqOn (i : J) : P.map k.op (e i) = P.map k.op (e j) := by
    let l : B ⟶ N i := homOfLE (by
      rintro _ ⟨z, hz, rfl⟩
      exact Set.mem_iInter.mp (hT hz).2.1 i)
    have res (f : N i ⟶ U) (b : P.obj (op U)) :
        P.map k.op b = P.map l.op (P.map f.op b) := by
      have hcomp : l ≫ f = k := Subsingleton.elim _ _
      rw [← hcomp, op_comp, P.map_comp, ConcreteCategory.comp_apply]
    rw [res (Nle i), res (Nle' i), hN i]
  have hrestrict : P.map k.op c = P.map k.op (e j) := by
    apply cochain_ext
    intro a
    rw [simplexValue_restriction, simplexValue_restriction]
    let b := (TopCat.toSSet.map ((Opens.toTopCat X).map k)).app (op ⦋n⦌) a
    let bMap := ((Opens.toTopCat X).obj U).toSSetObjEquiv (op ⦋n⦌) b
    have hb (t : Convexity.StdSimplex ℝ (Fin (n + 1))) : bMap t ∈ T := by
      have h : (bMap t).val ∈ Subtype.val '' T :=
        (((Opens.toTopCat X).obj B).toSSetObjEquiv (op ⦋n⦌) a t).property
      obtain ⟨z, hz, hze⟩ := h
      rwa [Subtype.val_injective hze] at hz
    have h : ∃ i, Set.range bMap ⊆ W i := by
      refine ⟨j, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact (hT (hb t)).1
    change simplexValue c b = simplexValue (e j) b
    dsimp only [c]
    rw [simplexValue_cochainOfValues, dite_eq_left h]
    have hi : y ∈ closure (W h.choose) := by
      by_contra hn
      let t : Convexity.StdSimplex ℝ (Fin (n + 1)) := Classical.choice inferInstance
      have ht := Set.mem_iInter₂.mp (hT (hb t)).2.2 h.choose hn
      exact ht (subset_closure (h.choose_spec ⟨t, rfl⟩))
    have he := congrArg (fun d ↦ simplexValue d a) (eqOn ⟨h.choose, hi⟩)
    rw [simplexValue_restriction, simplexValue_restriction] at he
    exact he
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx η c,
    P.germ_ext B hBx k k hrestrict, TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact hgerm y j (hWV j (subset_closure hj))

/-- Sheafified singular cochains extend to any larger open once the smaller
open is regular and paracompact. -/
theorem sheafComplex_restrict_surjective (X : TopCat.{u}) (n : ℕ)
    {U V : Opens X} (i : U ⟶ V) [RegularSpace U] [ParacompactSpace U] :
    Function.Surjective (((sheafComplex X).X n).obj.map i.op) := by
  let η := sheafificationUnit X n
  intro s
  obtain ⟨c, hc⟩ := sheafificationUnit_surjective X n U s
  obtain ⟨d, hd⟩ := presheafComplex_restrict_surjective X n i.op c
  refine ⟨η.app (op V) d, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← η.naturality, ConcreteCategory.comp_apply, hd]
  exact hc

/-- When every open of a regular space is paracompact, the sheafified singular
cochain complex is degreewise flasque. -/
theorem sheafComplex_isFlasque (X : TopCat.{u}) (n : ℕ)
    [RegularSpace X] [∀ U : Opens X, ParacompactSpace U] :
    ((sheafComplex X).X n).IsFlasque where
  epi i := (AddCommGrpCat.epi_iff_surjective _).mpr (sheafComplex_restrict_surjective X n i.unop)

instance sheafComplex_isFlasque_of_pseudoMetrizableSpace (X : TopCat.{u}) (n : ℕ)
    [PseudoMetrizableSpace X] : ((sheafComplex X).X n).IsFlasque := by
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  have : ∀ U : Opens X, ParacompactSpace U := fun _ ↦ inferInstance
  exact sheafComplex_isFlasque X n

end HigherToposTheory.SingularCochainSheaf
