module

import HigherToposTheory.Chapter1.FiniteCWSimplicialModels
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.SingleObj

/-!
# Witnesses for finite simplicial models of finite CW presentations

This file records concrete mathematical witnesses for the converse direction of
[HTT Example 1.2.14.2, p. 49](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=67):
* Bouquet of two loops (parallel edges / loops): two independently assigned paths
  with identical endpoints (`twoLoops`).
* Positive-dimensional nontrivial attaching map `a^2 : ∂Δ[2] → S¹` (`DoubleAttach`):
  realizes as a pushout, has boundary degree `2`, admits no extension across `Δ[2]`
  and no retraction from the 2-cell pushout, and has a finite simplicial model.
* Non-injective vertex map witness (`two_one`): strict naturality of barycentric
  flattening fails (`2 / 3 ≠ 1 / 2`), showing that homotopy naturality is essential.
* Non-injective base change witness (`noninjective_base_change`) and marking
  sensitivity of the cone–disk pair (`marking_sensitive`).
* Disk and old-skeleton separation controls (`disk_control`, `old_control`) and
  poset mapping-cylinder non-injective collapse test (`collapse_test`).
* Concrete finite classical CW complex instantiation (`Bool` with its 0-cells).
-/

open CategoryTheory CategoryTheory.Limits SSet Convexity Metric Set Topology Opposite
open HigherToposTheory HigherToposTheory.AttachmentHomotopy
open HigherToposTheory.FinitePosetAttachment HigherToposTheory.PosetRealizationGeometry
open HigherToposTheory.FiniteSimplicialApproximation
open HigherToposTheory.FiniteSimplicialApproximation.StarRealization
open HigherToposTheory.FiniteSimplicialApproximation.FaceComparison
open HigherToposTheory.FiniteCellAssembly HigherToposTheory.FiniteCWSimplicialModels
open scoped Simplicial unitInterval

namespace FiniteCWSimplicialModelExamples

noncomputable section

/-- Two loop edges with coincident endpoints can be assigned independently. -/
theorem twoLoops (Y : TopCat.{0}) (y : Y) (p q : TopCat.I.{0} ⟶ Y)
    (p₀ : p 0 = y) (p₁ : p 1 = y) (q₀ : q 0 = y) (q₁ : q 1 = y) :
    let v : Bool → Bool → Unit := fun _ _ => ()
    ∃ f : toTop.obj (FiniteGraph.model v) ⟶ Y,
      (FiniteGraph.graphHom v Y f).points () = y ∧
      (FiniteGraph.graphHom v Y f).paths false = p ∧
      (FiniteGraph.graphHom v Y f).paths true = q := by
  dsimp only
  let v : Bool → Bool → Unit := fun _ _ => ()
  let s : FiniteGraph.Paths v Y :=
    { points := fun _ => y
      paths := fun b => if b then q else p
      meets := by intro e b; cases e <;> cases b <;> simp [FiniteGraph.endpointI, *] }
  refine ⟨(FiniteGraph.graphHom v Y).symm s, ?_⟩
  change ((FiniteGraph.graphHom v Y) ((FiniteGraph.graphHom v Y).symm s)).points () = _ ∧ _
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl, rfl, rfl⟩

namespace DoubleAttach

abbrev B := SingleObj (Multiplicative ℤ)
abbrev star : B := SingleObj.star _

def weight (x y : Fin 3) : ℤ := if x.val + 1 = y.val then 1 else 0

def pathSimplex {n : SimplexCategoryᵒᵖ} (a : (∂Δ[2] : SSet.{0}).obj n) :
    (nerve B).obj n where
  obj _ := star
  map {i j} _ :=
    Multiplicative.ofAdd (weight ((stdSimplex.asOrderHom a.val) i) ((stdSimplex.asOrderHom a.val) j))
  map_id i := by simp [weight, SingleObj.id_as_one]
  map_comp {i j k} h₁ h₂ := by
    change weight ((stdSimplex.asOrderHom a.val) i) ((stdSimplex.asOrderHom a.val) k) =
      weight ((stdSimplex.asOrderHom a.val) j) ((stdSimplex.asOrderHom a.val) k) +
      weight ((stdSimplex.asOrderHom a.val) i) ((stdSimplex.asOrderHom a.val) j)
    have h₁' := (stdSimplex.asOrderHom a.val).monotone (leOfHom h₁)
    have h₂' := (stdSimplex.asOrderHom a.val).monotone (leOfHom h₂)
    change (stdSimplex.asOrderHom a.val) i ≤ (stdSimplex.asOrderHom a.val) j at h₁'
    change (stdSimplex.asOrderHom a.val) j ≤ (stdSimplex.asOrderHom a.val) k at h₂'
    have miss : ¬ Function.Surjective (stdSimplex.asOrderHom a.val) := a.property
    have bad : ¬ (((stdSimplex.asOrderHom a.val) i).val = 0 ∧
        ((stdSimplex.asOrderHom a.val) j).val = 1 ∧
        ((stdSimplex.asOrderHom a.val) k).val = 2) := by
      rintro ⟨hi, hj, hk⟩
      apply miss
      intro t; fin_cases t
      · exact ⟨i, Fin.ext hi⟩
      · exact ⟨j, Fin.ext hj⟩
      · exact ⟨k, Fin.ext hk⟩
    simp only [weight]; split_ifs <;> omega

def bdW : (∂Δ[2] : SSet.{0}) ⟶ nerve B where
  app _ := ↾pathSimplex
  naturality _ _ _ := by rfl

set_option backward.isDefEq.respectTransparency false in
def edge (z : ℤ) : (Δ[1] : SSet.{0}) ⟶ nerve B :=
  yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := star) (X₁ := star) (Multiplicative.ofAdd z))

set_option backward.isDefEq.respectTransparency false in
theorem side (i : Fin 3) : boundary.ι i ≫ bdW = edge (if i = 1 then 0 else 1) := by
  apply yonedaEquiv.injective
  rw [edge, Equiv.apply_symm_apply]
  apply ComposableArrows.ext₁ (F := yonedaEquiv (boundary.ι i ≫ bdW))
    (G := ComposableArrows.mk₁ _) rfl rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  fin_cases i <;> rfl

abbrev loopComplex := (Subcomplex.range bdW).toSSet
abbrev attaching : (∂Δ[2] : SSet.{0}) ⟶ loopComplex := Subcomplex.toRange bdW
abbrev cellModel := pushout attaching ∂Δ[2].ι

theorem realize_pushout :
    IsPushout (toTop.map attaching) (toTop.map ∂Δ[2].ι)
      (toTop.map (pushout.inl attaching ∂Δ[2].ι))
      (toTop.map (pushout.inr attaching ∂Δ[2].ι)) :=
  (IsPushout.of_hasPushout attaching ∂Δ[2].ι).map toTop

def readEdge (e : (nerve B) _⦋1⦌) : ℤ := Multiplicative.toAdd e.hom

set_option backward.isDefEq.respectTransparency false in
theorem noExtension (F : (Δ[2] : SSet.{0}) ⟶ nerve B) (hF : ∂Δ[2].ι ≫ F = bdW) : False := by
  let t : ComposableArrows B 2 := yonedaEquiv F
  have hs (i : Fin 3) : readEdge ((nerve B).δ i t) = (if i = 1 then 0 else 1) := by
    have he : stdSimplex.δ i ≫ F = edge (if i = 1 then 0 else 1) := by
      rw [← boundary.ι_ι, Category.assoc, hF, side]
    have h := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ nerve B => readEdge (yonedaEquiv f)) he
    simp only [stdSimplex.yonedaEquiv_δ_comp, edge, Equiv.apply_symm_apply] at h
    exact h.trans (by fin_cases i <;> rfl)
  have hi := hs 1
  have hl := hs 2
  have hr := hs 0
  have add : readEdge ((nerve B).δ 1 t) =
      readEdge ((nerve B).δ 0 t) + readEdge ((nerve B).δ 2 t) := by
    change Multiplicative.toAdd (t.map' 0 2) =
      Multiplicative.toAdd (t.map' 1 2) + Multiplicative.toAdd (t.map' 0 1)
    exact congrArg Multiplicative.toAdd (t.map'_comp 0 1 2)
  rw [hi, hr, hl] at add
  norm_num at add

/-- The degree-2 attaching map admits no retraction onto the circle. -/
theorem noRetraction (r : cellModel ⟶ loopComplex)
    (hr : pushout.inl attaching ∂Δ[2].ι ≫ r = 𝟙 _) : False := by
  apply noExtension (pushout.inr attaching ∂Δ[2].ι ≫ r ≫ (Subcomplex.range bdW).ι)
  rw [← Category.assoc, ← pushout.condition, Category.assoc,
    ← Category.assoc (pushout.inl attaching ∂Δ[2].ι), hr, Category.id_comp]
  rfl

abbrev foldLeft := stdSimplex.{0}.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)

set_option backward.isDefEq.respectTransparency false in
theorem foldLeft_edge : foldLeft ≫ edge 1 = edge 0 := by
  apply yonedaEquiv.injective
  conv_rhs => rw [edge, Equiv.apply_symm_apply]
  apply ComposableArrows.ext₁ (F := yonedaEquiv (foldLeft ≫ edge 1))
    (G := ComposableArrows.mk₁ _) rfl rfl
  rfl

theorem range_is_one_edge : Subcomplex.range bdW = Subcomplex.range (edge 1) := by
  apply le_antisymm
  · intro n x hx
    obtain ⟨⟨a, ha⟩, rfl⟩ := hx
    have orig := ha
    rw [boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at ha
    obtain ⟨i, hi⟩ := ha
    rw [← stdSimplex.range_δ] at hi
    obtain ⟨t, ht⟩ := hi
    have heq : (boundary.ι i).app n t = ⟨a, orig⟩ := Subtype.ext ht
    have hw := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ nerve B => f.app n t) (side i)
    change bdW.app n ((boundary.ι i).app n t) = _ at hw
    rw [heq] at hw
    split_ifs at hw
    · rw [hw, ← foldLeft_edge]
      exact ⟨foldLeft.app n t, rfl⟩
    · exact ⟨t, hw.symm⟩
  · rintro n x ⟨t, rfl⟩
    refine ⟨(boundary.ι (0 : Fin 3)).app n t, ?_⟩
    exact congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ nerve B => f.app n t) (side 0)

abbrev eval₁ {n} (x : (Δ[1] : SSet.{0}).obj n) := stdSimplex.asOrderHom x

theorem readTransition {n : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{0}).obj n)
    (i j : Fin (n.unop.len + 1)) (h : i ≤ j) :
    Multiplicative.toAdd (((edge 1).app n x).map (homOfLE h)) =
      ((eval₁ x j).val : ℤ) - (eval₁ x i).val := by
  have aux (a b : Fin 2) (ha : a ≤ b) :
      Multiplicative.toAdd (ComposableArrows.Mk₁.map (X₀ := star) (X₁ := star)
        (Multiplicative.ofAdd (1 : ℤ)) a b ha) = (b.val : ℤ) - a.val := by
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) ha)
  exact aux _ _ ((eval₁ x).monotone h)

def vertexAt {n : SimplexCategoryᵒᵖ} (b : Fin 2) : (Δ[1] : SSet.{0}).obj n :=
  stdSimplex.objEquiv.symm (SimplexCategory.const _ _ b)

theorem eq_or_endpoints {n : SimplexCategoryᵒᵖ} (x y : (Δ[1] : SSet.{0}).obj n)
    (h : (edge 1).app n x = (edge 1).app n y) :
    x = y ∨ (∃ a b : Fin 2, x = vertexAt a ∧ y = vertexAt b) := by
  have dif (j : Fin (n.unop.len + 1)) :
      ((eval₁ x j).val : ℤ) - (eval₁ x 0).val = ((eval₁ y j).val : ℤ) - (eval₁ y 0).val := by
    simpa only [readTransition] using congrArg
      (fun t : ComposableArrows B n.unop.len => Multiplicative.toAdd (t.map (homOfLE (Fin.zero_le j)))) h
  have ext' (p q : (Δ[1] : SSet.{0}).obj n)
      (hpq : ∀ j, eval₁ p j = eval₁ q j) : p = q := by
    apply stdSimplex.objEquiv.injective
    ext j : 3
    exact hpq j
  by_cases h0 : eval₁ x 0 = eval₁ y 0
  · left; apply ext'; intro j; apply Fin.ext
    have hh := dif j; rw [h0] at hh; omega
  · right; refine ⟨eval₁ x 0, eval₁ y 0, ?_, ?_⟩
    all_goals
      apply ext'; intro j; apply Fin.ext
      have h1 := dif j
      have lx := (eval₁ x).monotone (Fin.zero_le j)
      have ly := (eval₁ y).monotone (Fin.zero_le j)
      simp only [Fin.ext_iff] at h0
      change _ = (eval₁ _ 0).val
      omega

abbrev faces (i : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ i
abbrev circle := coequalizer (faces 0) (faces 1)
abbrev q : (Δ[1] : SSet.{0}) ⟶ circle := coequalizer.π (faces 0) (faces 1)
abbrev chart : (Δ[1] : SSet.{0}) ⟶ loopComplex :=
  Subcomplex.lift (edge 1) (by rw [range_is_one_edge])

set_option backward.isDefEq.respectTransparency false in
theorem chart_loop : faces 0 ≫ chart = faces 1 ≫ chart := by
  rw [← cancel_mono (Subcomplex.range bdW).ι]
  simp only [Category.assoc, chart, Subcomplex.lift_ι]
  apply yonedaEquiv.injective
  apply ComposableArrows.ext₀
  apply Subsingleton.elim

def circleToLoop : circle ⟶ loopComplex := coequalizer.desc chart chart_loop
theorem q_circleToLoop : q ≫ circleToLoop = chart := coequalizer.π_desc _ _

theorem q_ends {n : SimplexCategoryᵒᵖ} (a b : Fin 2) :
    q.app n (vertexAt a) = q.app n (vertexAt b) := by
  have ht := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ circle =>
    f.app n (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)))
    (coequalizer.condition (faces 0) (faces 1))
  fin_cases a <;> fin_cases b <;> first | rfl | assumption | symm; assumption

instance circleIsoWitness : IsIso circleToLoop := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  apply (isIso_iff_bijective _).2
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := (surjective_of_epi (q.app n)) x
    obtain ⟨b, rfl⟩ := (surjective_of_epi (q.app n)) y
    have hf (c : (Δ[1] : SSet.{0}).obj n) : circleToLoop.app n (q.app n c) = chart.app n c :=
      congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ loopComplex => f.app n c) q_circleToLoop
    rw [hf, hf] at hxy
    have hh : (edge 1).app n a = (edge 1).app n b := congrArg Subtype.val hxy
    obtain h | ⟨u, v, hu, hv⟩ := eq_or_endpoints a b hh
    · rw [h]
    · rw [hu, hv]; exact q_ends _ _
  · rintro ⟨a, ha⟩
    rw [range_is_one_edge] at ha
    obtain ⟨c, hc⟩ := ha
    refine ⟨q.app n c, ?_⟩
    apply Subtype.ext
    exact (congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ loopComplex => (f.app n c).val)
      q_circleToLoop).trans hc

set_option backward.isDefEq.respectTransparency false in
theorem boundaryValue : readEdge (yonedaEquiv (boundary.ι 0 ≫ bdW)) -
    readEdge (yonedaEquiv (boundary.ι 1 ≫ bdW)) +
    readEdge (yonedaEquiv (boundary.ι 2 ≫ bdW)) = 2 := by
  rw [side, side, side]
  rfl

theorem cell_finite : cellModel.Finite := by
  apply SSet.finite_of_isColimit (pushoutIsPushout attaching ∂Δ[2].ι)
  rintro (_ | _ | _) <;> dsimp [span] <;> infer_instance

end DoubleAttach

/-- Non-injective vertex map witness: strict naturality of barycentric flattening fails
(`2 / 3 ≠ 1 / 2`), showing that homotopy naturality (`realizedComparison`) is essential. -/
def dropV (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0
def oneFull (V : Type*) [Fintype V] : Set (Finset V) := {Finset.univ}

theorem dropSimp : SimpMap (K := oneFull (Fin 3)) (L := oneFull (Fin 2)) dropV := by
  intro t _ _
  exact ⟨Finset.univ, Set.mem_singleton _, Finset.subset_univ _⟩

def triangle : Faces (oneFull (Fin 3)) :=
  ⟨Finset.univ, Finset.univ_nonempty, Finset.univ, Set.mem_singleton _, Finset.Subset.rfl⟩

theorem two_one :
    (FaceComparison.left dropV dropSimp (point triangle)).val.weights 0 = 2 / 3 ∧
      (FaceComparison.right dropV dropSimp (point triangle)).val.weights 0 = 1 / 2 := by
  classical
  constructor
  · rw [left_pt]
    change Finsupp.mapDomain dropV (coeff triangle).weights (dropV 0) = _
    rw [Finsupp.mapDomain_apply_eq_sum]
    rw [show (coeff triangle).weights.support = Finset.univ from center_support _ _]
    have hh : (Finset.univ.filter (fun i : Fin 3 => dropV i = dropV 0)) = {0, 1} := by decide
    rw [hh]
    have hc (j : Fin 3) : (coeff triangle).weights j = (1 / 3 : ℝ) := by
      change (if j ∈ (Finset.univ : Finset (Fin 3)) then
        (((Finset.univ : Finset (Fin 3)).card : ℝ)⁻¹) else 0) = _
      norm_num
    norm_num [hc]
  · rw [right_pt]
    have hh : triangle.val.image dropV = Finset.univ := by decide
    change (if (0 : Fin 2) ∈ triangle.val.image dropV then
      (((triangle.val.image dropV).card : ℝ)⁻¹) else 0) = _
    rw [hh]; norm_num

/-- Non-injective attaching map in Barmak's poset cylinder preserves tagged source vertices
and keeps the apex incomparable with the target. -/
def collapse : Fin 2 →o Fin 1 := OrderHom.const _ 0

theorem collapse_test :
    (ICyl collapse 0 ≠ ICyl collapse 1) ∧
    projCyl collapse (ICyl collapse 0) = projCyl collapse (ICyl collapse 1) ∧
    ¬ ((Obj.apex : Obj collapse) ≤ .dst 0) ∧ ¬ ((Obj.dst 0 : Obj collapse) ≤ .apex) := by
  refine ⟨?_, rfl, fun h => h, fun h => h⟩
  intro h
  have hh := congrArg Subtype.val h
  injection hh with hp
  exact Fin.zero_ne_one hp

/-- Distinct boundary markings produce distinct cone–disk homeomorphisms even though
the closed disk itself is contractible. -/
theorem marking_sensitive {P E : Type} [PartialOrder P] [Fintype P] [Fintype E] [Nonempty P]
    (e₁ e₂ : ConePair.S P ≃ₜ ConePair.Sphere E) (a : ConePair.S P) (h : e₁ a ≠ e₂ a) :
    ConePair.diskHomeo e₁ (ConePair.base a) ≠ ConePair.diskHomeo e₂ (ConePair.base a) ∧
      ConePair.diskHomeo e₁ ConePair.apex = ConePair.diskHomeo e₂ ConePair.apex := by
  refine ⟨fun he => h (Subtype.ext ?_),
    Subtype.ext ((ConePair.diskHomeo_apex e₁).trans (ConePair.diskHomeo_apex e₂).symm)⟩
  exact (ConePair.diskHomeo_base e₁ a).symm.trans
    ((congrArg Subtype.val he).trans (ConePair.diskHomeo_base e₂ a))

/-- Concrete finite classical CW structure on `Bool` (two 0-cells, no higher cells)
showing that the classical finite CW hypotheses are inhabited. -/
private theorem bool_finiteCW : RelCWComplex.Finite (Set.univ : Set Bool) where
  eventually_isEmpty_cell := Filter.eventually_atTop.mpr ⟨1, fun n hn => by
    cases n with
    | zero => omega
    | succ _ => exact inferInstanceAs (IsEmpty PEmpty)⟩
  finite_cell n := by
    cases n with
    | zero => exact inferInstanceAs (Finite (Set.univ : Set Bool))
    | succ _ => exact inferInstanceAs (Finite PEmpty)

example : ∃ K : SSet.{0}, K.Finite ∧ Nonempty (ContinuousMap.HomotopyEquiv |K| Bool) :=
  letI := bool_finiteCW
  exists_finite_simplicialModel_of_classicalCW Bool

end
end FiniteCWSimplicialModelExamples
