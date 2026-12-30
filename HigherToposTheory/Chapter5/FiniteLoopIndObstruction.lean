module

public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.RingTheory.Finiteness.Basic
public import HigherToposTheory.Chapter5.AbelianGroupIndCompletion
public import Mathlib.Algebra.Category.ModuleCat.Ulift

import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.KappaContinuity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# The finite-loop obstruction for Ind-completion

[HTT Warning 5.3.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=428),
April 2017, printed p. 410. Proposition 5.3.5.15 fails when the finite poset is
replaced by the finite simplicial set obtained by identifying the two endpoints of
the walking edge. A diagram on this loop is an object with an endomorphism. The
rational endomorphism dividing by an integer greater than one is not a filtered
colimit of endomorphisms of finitely generated abelian groups.

Misprint: the printed example is the map `q ↦ nq`, which is a filtered colimit of
endomorphisms of finitely generated abelian groups: multiplication by `n` preserves
each subgroup `(1/k!)ℤ`, and `ℚ` is their union. The intended map is `q ↦ q / n`
(`rationalDivision`), which is used here.

We prove this in three forms.
* `no_filteredColimit`: in the simplicial function space of diagrams from the finite
  loop to the nerve of abelian groups, the rational division vertex is not the colimit
  of any filtered simplicial diagram whose vertices have finitely generated groups.
* `not_isColimit_indYoneda`: in the ordinary category of loop diagrams in
  `Ind (FGModuleCat ℤ)`, identified with abelian groups by
  `AbelianGroupIndCompletion.abelianGroupIndEquivalence`, rational division is not a
  colimit of loop diagrams of finitely generated groups included by `Ind.yoneda`.
* `not_essSurj_of_preservesFilteredColimits`: hence no functor
  `Ind (Fun(loop, FG)) ⥤ Fun(loop, Ind FG)` that extends the Yoneda inclusion and
  preserves filtered colimits is essentially surjective. This is the failure of the
  comparison of Proposition 5.3.5.15 for the finite loop.

Filteredness of the index is not needed for the last two forms. The statement for the
`∞`-categorical comparison of Proposition 5.3.5.15 is in
`HigherToposTheory.Chapter5.FiniteLoopIndComparison`.
-/
public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem exists_uniformDenominator {M : Type u} [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M] (f : M →ₗ[ℤ] ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : M, ∃ z : ℤ, (d : ℚ) * f x = (z : ℚ) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := M)
  let d := ∏ x ∈ s, (f x).den
  have hd : 0 < d := Finset.prod_pos (fun x _ ↦ Rat.den_pos (f x))
  have hgen (x : M) (hx : x ∈ (↑s : Set M)) : ∃ z : ℤ, (d : ℚ) * f x = (z : ℚ) := by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x ↦ (f x).den) hx
    change d = (f x).den * m at hm
    refine ⟨(m : ℤ) * (f x).num, ?_⟩
    calc
      (d : ℚ) * f x = (m : ℚ) * (f x * (f x).den) := by rw [hm]; push_cast; ring
      _ = (((m : ℤ) * (f x).num : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; rfl
  refine ⟨d, hd, fun x ↦ ?_⟩
  have hx : x ∈ Submodule.span ℤ (↑s : Set M) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ ↦ ∃ z : ℤ, (d : ℚ) * f x = (z : ℚ)) hgen ?_ ?_ ?_ hx
  · exact ⟨0, by simp⟩
  · rintro a b _ _ ⟨z, hz⟩ ⟨w, hw⟩
    exact ⟨z + w, by rw [map_add, mul_add, hz, hw, Int.cast_add]⟩
  · rintro a b _ ⟨z, hz⟩
    refine ⟨a * z, ?_⟩
    change (d : ℚ) * f ((inferInstance : Module ℤ M).smul a b) = ((a * z : ℤ) : ℚ)
    rw [int_smul_eq_zsmul (inferInstance : Module ℤ M), map_zsmul,
      _root_.zsmul_eq_mul (f b) a, mul_left_comm, hz, Int.cast_mul]

/-- Every map from a finitely generated abelian group which intertwines its given
endomorphism with division by `n > 1` has zero image. -/
theorem linearMap_eq_zero_of_intertwines_rationalDivision {M : Type u} [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M] {n : ℕ} (hn : 1 < n) (T : M →ₗ[ℤ] M) (f : M →ₗ[ℤ] ℚ)
    (hf : ∀ x, f (T x) = f x / (n : ℚ)) : f = 0 := by
  obtain ⟨d, hd, hden⟩ := exists_uniformDenominator f
  have hnq : (1 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  ext x
  change f x = 0
  by_contra hx
  have hi (k : ℕ) : f ((T^[k]) x) = f x / (n : ℚ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', hf, ih, pow_succ, div_div]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |(d : ℚ) * f x| hnq
  obtain ⟨z, hz⟩ := hden ((T^[k]) x)
  have hpow : 0 < (n : ℚ) ^ k := pow_pos (zero_lt_one.trans hnq) _
  rw [hi, ← mul_div_assoc] at hz
  have hz0 : z ≠ 0 := by
    intro hz'
    have hzq : (z : ℚ) = 0 := by exact_mod_cast hz'
    exact (div_ne_zero (mul_ne_zero hdq.ne' hx) hpow.ne') (hz.trans hzq)
  have hzle : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz0
  have hzlt : |(z : ℚ)| < 1 := by
    rw [← hz, abs_div, abs_of_pos hpow]
    exact (div_lt_one hpow).2 hk
  exact (not_lt_of_ge hzle) hzlt

namespace FiniteLoopIndObstruction

/-- The finite simplicial set obtained by identifying the two endpoints of the walking edge. -/
abbrev loop : SSet.{u} :=
  coequalizer (stdSimplex.δ.{u} (0 : Fin 2)) (stdSimplex.δ.{u} (1 : Fin 2))

/-- The original loop edge is the quotient of the walking edge. -/
abbrev loopEdge : (Δ[1] : SSet.{u}) ⟶ loop :=
  coequalizer.π (stdSimplex.δ.{u} (0 : Fin 2)) (stdSimplex.δ.{u} (1 : Fin 2))

instance : (loop : SSet.{u}).Finite := SSet.finite_of_epi (loopEdge : (Δ[1] : SSet.{u}) ⟶ loop)

/-- The two endpoints of the original edge coincide in the actual quotient. -/
theorem loopEdge_endpoints :
    stdSimplex.δ (0 : Fin 2) ≫ (loopEdge : (Δ[1] : SSet.{u}) ⟶ loop) =
      stdSimplex.δ (1 : Fin 2) ≫ loopEdge :=
  coequalizer.condition (stdSimplex.δ.{u} (0 : Fin 2)) (stdSimplex.δ.{u} (1 : Fin 2))

/-- The rational module endomorphism `q ↦ q / n` of the warning. The printed `q ↦ nq` is a
misprint, since multiplication by `n` is a filtered colimit of endomorphisms of finitely generated
abelian groups. -/
@[expose]
def rationalDivision (n : ℕ) : ℚ →ₗ[ℤ] ℚ :=
  ((n : ℚ)⁻¹) • LinearMap.id

@[simp]
theorem rationalDivision_apply (n : ℕ) (q : ℚ) : rationalDivision n q = q / (n : ℚ) := by
  change (n : ℚ)⁻¹ * q = q / (n : ℚ)
  rw [div_eq_mul_inv, mul_comm]

/-- The product comparison for the homotopy category functor, with the first factor fixed. -/
private def hoTensorLeftIso (K : SSet.{u}) :
    hoFunctor ⋙ tensorLeft (hoFunctor.obj K) ≅ tensorLeft K ⋙ hoFunctor :=
  NatIso.ofComponents (fun L ↦ Functor.Monoidal.μIso hoFunctor K L)
    (fun f ↦ Functor.LaxMonoidal.μ_natural_right hoFunctor K f)

/-- The internal Hom into an ordinary nerve is the nerve of the ordinary functor category
on the homotopy category of the original parameter. -/
def functorNerveIso (K : SSet.{u}) (C : Cat.{u, u}) :
    (ihom K).obj (nerveFunctor.obj C) ≅ nerve (K.HomotopyCategory ⥤ C) :=
  ((conjugateIsoEquiv ((ihom.adjunction K).comp nerveAdjunction)
    (nerveAdjunction.comp (ihom.adjunction (hoFunctor.obj K)))) (hoTensorLeftIso K)).app C

private theorem functorNerveIso_transpose (K T : SSet.{u}) (C : Cat.{u, u})
    (v : T ⟶ (ihom K).obj (nerveFunctor.obj C)) :
    uncurry ((nerveAdjunction.homEquiv T ((ihom (hoFunctor.obj K)).obj C)).symm
      (v ≫ (functorNerveIso K C).hom)) =
      (Functor.Monoidal.μIso hoFunctor K T).hom ≫
        (nerveAdjunction.homEquiv (K ⊗ T) C).symm (uncurry v) := by
  let a := (ihom.adjunction K).comp nerveAdjunction
  let b := nerveAdjunction.comp (ihom.adjunction (hoFunctor.obj K))
  let α := hoTensorLeftIso K
  let τ := (conjugateEquiv a b α.hom)
  have h (d : T ⟶ (ihom K).obj (nerveFunctor.obj C)) :
      (b.homEquiv T C).symm (d ≫ τ.app C) = α.hom.app T ≫ (a.homEquiv T C).symm d := by
    have hτ := conjugateEquiv_counit a b α.hom C
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    change (hoFunctor ⋙ tensorLeft (hoFunctor.obj K)).map d ≫
      ((hoFunctor ⋙ tensorLeft (hoFunctor.obj K)).map (τ.app C) ≫ b.counit.app C) = _
    rw [hτ]
    exact α.hom.naturality_assoc
      (show T ⟶ (nerveFunctor ⋙ ihom K).obj C from d) (a.counit.app C)
  have hv := h v
  dsimp only [a, b] at hv
  rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv,
    Equiv.symm_trans_apply, Equiv.symm_trans_apply] at hv
  exact hv

set_option backward.isDefEq.respectTransparency false in
private theorem nerveAdjunction_transpose_toFunctor (K : SSet.{u}) (C : Cat.{u, u})
    (f : K ⟶ nerveFunctor.obj C) :
    ((nerveAdjunction.homEquiv K C).symm f).toFunctor =
      Truncated.HomotopyCategory.descOfTruncation ((SSet.truncation 2).map f) := by
  rw [nerveAdjunction, Adjunction.homEquiv_ofNatIsoRight_symm_apply, Adjunction.comp_homEquiv]
  have hh : (((SSet.coskAdj 2).homEquiv K (Nerve.nerveFunctor₂.obj C)).symm
      (f ≫ Nerve.cosk₂Iso.hom.app C)) = (SSet.truncation 2).map f := by
    rw [Adjunction.homEquiv_naturality_left_symm]
    have hu : ((SSet.coskAdj 2).homEquiv (nerveFunctor.obj C) (Nerve.nerveFunctor₂.obj C)).symm
        (Nerve.cosk₂Iso.hom.app C) = 𝟙 _ := by
      change ((SSet.coskAdj 2).homEquiv (nerveFunctor.obj C) _).symm
        ((SSet.coskAdj 2).unit.app (nerveFunctor.obj C)) = 𝟙 _
      let a := SSet.coskAdj 2
      let X := nerveFunctor.obj C
      let e := a.homEquiv X ((SSet.truncation 2).obj X)
      have h : e (𝟙 _) = a.unit.app X := by
        change a.unit.app X ≫ (SSet.Truncated.cosk 2).map (𝟙 _) = a.unit.app X
        rw [CategoryTheory.Functor.map_id]
        exact Category.comp_id (show X ⟶ (SSet.Truncated.cosk 2).obj ((SSet.truncation 2).obj X)
          from a.unit.app X)
      exact (congrArg e.symm h).symm.trans (e.symm_apply_apply _)
    rw [hu, Category.comp_id]
  change ((Truncated.nerve₂Adj.homEquiv _ _).symm
    (((SSet.coskAdj 2).homEquiv _ _).symm (f ≫ Nerve.cosk₂Iso.hom.app C))).toFunctor = _
  rw [hh]
  simp only [Truncated.nerve₂Adj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl


private theorem functorNerveIso_unit (K : SSet.{u}) (C : Cat.{u, u})
    (f : K ⟶ nerveFunctor.obj C) :
    uncurry' (Functor.LaxMonoidal.ε hoFunctor.{u} ≫
      (nerveAdjunction.homEquiv (𝟙_ SSet) ((ihom (hoFunctor.obj K)).obj C)).symm
        (curry' f ≫ (functorNerveIso K C).hom)) = (nerveAdjunction.homEquiv K C).symm f := by
  let ε := Functor.LaxMonoidal.ε hoFunctor.{u}
  let w : (𝟙_ SSet.{u}) ⟶ nerveFunctor.obj ((ihom (hoFunctor.obj K)).obj C) :=
    curry' f ≫ (functorNerveIso K C).hom
  let b : hoFunctor.obj (𝟙_ SSet.{u}) ⟶ (ihom (hoFunctor.obj K)).obj C :=
    (nerveAdjunction.homEquiv (𝟙_ SSet) ((ihom (hoFunctor.obj K)).obj C)).symm w
  have hi : (ρ_ (hoFunctor.obj K)).inv ≫ hoFunctor.obj K ◁ ε ≫
      Functor.LaxMonoidal.μ hoFunctor K (𝟙_ SSet) = hoFunctor.map (ρ_ K).inv :=
    Functor.LaxMonoidal.right_unitality_inv hoFunctor K
  have hh : uncurry b = Functor.LaxMonoidal.μ hoFunctor K (𝟙_ SSet) ≫
      (nerveAdjunction.homEquiv (K ⊗ 𝟙_ SSet) C).symm ((ρ_ K).hom ≫ f) := by
    have h := functorNerveIso_transpose K (𝟙_ SSet) C (curry' f)
    exact h.trans (congrArg (fun g ↦ (Functor.Monoidal.μIso hoFunctor K (𝟙_ SSet)).hom ≫
      (nerveAdjunction.homEquiv (K ⊗ 𝟙_ SSet) C).symm g) (uncurry_curry ((ρ_ K).hom ≫ f)))
  change uncurry' (ε ≫ b) = _
  rw [uncurry', uncurry_natural_left, hh, reassoc_of% hi,
    ← Adjunction.homEquiv_naturality_left_symm, Iso.inv_hom_id_assoc]

attribute [local instance] uliftCategory in
private theorem uncurry'_toFunctor_obj {A B T : Cat.{u, u}}
    (b : T ⟶ (ihom A).obj B) (ε : (𝟙_ Cat.{u, u}) ⟶ T) :
    (uncurry' (ε ≫ b)).toFunctor = b.toFunctor.obj (ε.toFunctor.obj ⟨⟨⟨⟩⟩⟩) := by
  rw [uncurry', uncurry]
  change ((ρ_ A).inv ≫ ((Cat.closed A).adj.homEquiv _ _).symm (ε ≫ b)).toFunctor = _
  delta Cat.closed
  dsimp only
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change CategoryTheory.Prod.sectL A (⟨⟨⟨⟩⟩⟩ : Cat.chosenTerminal.{u, u}) ⋙
    CategoryTheory.Functor.uncurry.obj (ε.toFunctor ⋙ b.toFunctor).flip = _
  refine CategoryTheory.Functor.ext (fun _ ↦ ?_) ?_
  · rfl
  intro x y f
  let z : Cat.chosenTerminal.{u, u} := ⟨⟨⟨⟩⟩⟩
  change (b.toFunctor.obj (ε.toFunctor.obj z)).map f ≫
    ((ε.toFunctor ⋙ b.toFunctor).map (𝟙 z)).app y =
      eqToHom _ ≫ (b.toFunctor.obj (ε.toFunctor.obj z)).map f ≫ eqToHom _
  rw [CategoryTheory.Functor.map_id]
  change (b.toFunctor.obj (ε.toFunctor.obj z)).map f ≫ 𝟙 _ =
    𝟙 _ ≫ (b.toFunctor.obj (ε.toFunctor.obj z)).map f ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

/-- On vertices, the comparison decodes the original simplicial diagram by the nerve
adjunction, so it preserves its evaluations and edge maps. -/
theorem functorNerveIso_vertex (K : SSet.{u}) (C : Cat.{u, u}) (f : K ⟶ nerveFunctor.obj C) :
    nerveEquiv (C := K.HomotopyCategory ⥤ C)
      ((functorNerveIso K C).hom.app (op ⦋0⦌)
        (functionSpaceVertexEquiv K (nerveFunctor.obj C) f)) =
      Truncated.HomotopyCategory.descOfTruncation ((SSet.truncation 2).map f) := by
  let D : Cat.{u, u} := (ihom (hoFunctor.obj K)).obj C
  let w : (𝟙_ SSet.{u}) ⟶ nerveFunctor.obj D := curry' f ≫ (functorNerveIso K C).hom
  let b : hoFunctor.obj (𝟙_ SSet.{u}) ⟶ D := (nerveAdjunction.homEquiv (𝟙_ SSet) D).symm w
  let x : (𝟙_ SSet.{u}).HomotopyCategory := SSet.HomotopyCategory.mk PUnit.unit
  have hb : b.toFunctor = Truncated.HomotopyCategory.descOfTruncation
      ((SSet.truncation 2).map w) := nerveAdjunction_transpose_toFunctor _ _ w
  have he : b.toFunctor.obj x = ((nerveAdjunction.homEquiv K C).symm f).toFunctor := by
    have h := congrArg Cat.Hom.toFunctor (functorNerveIso_unit K C f)
    exact (uncurry'_toFunctor_obj b (Functor.LaxMonoidal.ε hoFunctor.{u})).symm.trans h
  have hv : b.toFunctor.obj x = nerveEquiv (C := K.HomotopyCategory ⥤ C)
      ((functorNerveIso K C).hom.app (op ⦋0⦌)
        (functionSpaceVertexEquiv K (nerveFunctor.obj C) f)) :=
    congrArg (fun F : (𝟙_ SSet.{u}).HomotopyCategory ⥤ D ↦ F.obj x) hb
  exact hv.symm.trans (he.trans (nerveAdjunction_transpose_toFunctor K C f))

/-- The initial endpoint names the unique vertex of the loop. -/
def loopVertex : (loop : SSet.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ 1 ≫ loopEdge)

private theorem loopPoint_eq (i : Fin 2) :
    stdSimplex.δ i ≫ (loopEdge : (Δ[1] : SSet.{u}) ⟶ loop) = stdSimplex.δ 1 ≫ loopEdge := by
  fin_cases i
  · exact loopEdge_endpoints
  · rfl

/-- The quotient loop has one vertex. -/
theorem eq_loopVertex (x : (loop : SSet.{u}) _⦋0⦌) : x = loopVertex := by
  have hs : Function.Surjective (loopEdge.app (op ⦋0⦌)) :=
    (CategoryTheory.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app _).1 inferInstance _)
  obtain ⟨y, rfl⟩ := hs x
  obtain ⟨i, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective y
  change loopEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = loopVertex
  have h (j : Fin 2) : SSet.yonedaEquiv (stdSimplex.δ j.rev : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm j := by
    fin_cases j
    · change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) = stdSimplex.obj₀Equiv.symm 0
      rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
    · change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) = stdSimplex.obj₀Equiv.symm 1
      rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
  rw [← h, ← SSet.yonedaEquiv_comp, loopPoint_eq]
  rfl

/-- The edge based at the unique vertex of the actual simplicial loop. -/
def loopGenerator : (loop : SSet.{u}).Edge loopVertex loopVertex where
  edge := SSet.yonedaEquiv loopEdge
  src_eq := eq_loopVertex _
  tgt_eq := eq_loopVertex _

private theorem eq_loopObject (x : (loop : SSet.{u}).HomotopyCategory) :
    x = HomotopyCategory.mk loopVertex := by
  induction x using HomotopyCategory.rec with
  | mk x => rw [eq_loopVertex x]

/-- A given endomorphism determines a diagram on the actual simplicial loop. -/
def loopDiagram {C : Type u} [SmallCategory C] {A : C} (f : A ⟶ A) :
    loop ⟶ nerve C :=
  coequalizer.desc (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)) (by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp]
    have h := (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).apply_symm_apply
      (show (nerve C) _⦋1⦌ from ComposableArrows.mk₁ f)
    rw [h]
    apply nerveEquiv.injective
    rfl)

@[simp, reassoc]
theorem loopEdge_loopDiagram {C : Type u} [SmallCategory C] {A : C} (f : A ⟶ A) :
    loopEdge ≫ loopDiagram f = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) :=
  coequalizer.π_desc _ _

/-- The ordinary loop diagram, defined on the native homotopy category of the finite
simplicial loop. -/
def ordinaryLoopDiagram {C : Type u} [SmallCategory C] {A : C} (f : A ⟶ A) :
    (loop : SSet.{u}).HomotopyCategory ⥤ C :=
  Truncated.HomotopyCategory.descOfTruncation ((SSet.truncation 2).map (loopDiagram f))

private theorem ordinaryLoopDiagram_obj {C : Type u} [SmallCategory C] {A : C} (f : A ⟶ A) :
    (ordinaryLoopDiagram f).obj (HomotopyCategory.mk loopVertex) = A := by
  change nerveEquiv ((loopDiagram f).app (op ⦋0⦌) loopVertex) = A
  rw [loopVertex, ← SSet.yonedaEquiv_comp, Category.assoc, loopEdge_loopDiagram,
    SSet.stdSimplex.yonedaEquiv_δ_comp]
  have h := (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).apply_symm_apply
    (show (nerve C) _⦋1⦌ from ComposableArrows.mk₁ f)
  rw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryLoopDiagram_map {C : Type u} [SmallCategory C] {A : C} (f : A ⟶ A) :
    eqToHom (ordinaryLoopDiagram_obj f).symm ≫
      (ordinaryLoopDiagram f).map (HomotopyCategory.homMk loopGenerator) ≫
      eqToHom (ordinaryLoopDiagram_obj f) = f := by
  let E := (ordinaryLoopDiagram_obj f)
  change eqToHom E.symm ≫
    (ordinaryLoopDiagram f).map (HomotopyCategory.homMk loopGenerator) ≫ eqToHom E = f
  have he : SSet.yonedaEquiv (loopEdge ≫ loopDiagram f) = ComposableArrows.mk₁ f := by
    rw [loopEdge_loopDiagram]
    exact (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).apply_symm_apply
      (show (nerve C) _⦋1⦌ from ComposableArrows.mk₁ f)
  let e := (loopGenerator : (loop : SSet.{u}).Edge loopVertex loopVertex).toTruncated
  let φ := (SSet.truncation 2).map (loopDiagram f)
  change eqToHom E.symm ≫
    (Truncated.HomotopyCategory.descOfTruncation φ).map
      (Truncated.HomotopyCategory.homMk e) ≫ eqToHom E = f
  rw [Truncated.HomotopyCategory.descOfTruncation_map_homMk]
  have hedge : (e.map φ).edge = ComposableArrows.mk₁ f := by
    change (loopDiagram f).app _ (SSet.yonedaEquiv loopEdge) = _
    rw [← SSet.yonedaEquiv_comp, he]
  have hk : ComposableArrows.mk₁ (eqToHom E.symm ≫ nerve.homEquiv (e.map φ) ≫ eqToHom E) =
      ComposableArrows.mk₁ f := by
    rw [ComposableArrows.mk₁_eqToHom_comp, ComposableArrows.mk₁_comp_eqToHom,
      nerve.mk₁_homEquiv_apply, ComposableArrows.mk₁_hom]
    exact hedge
  apply (Arrow.mk_inj A A).1
  exact congrArg ComposableArrows.arrowEquiv hk

/-- Small presentation of the ordinary category of small abelian groups. -/
abbrev Ab := AsSmall.{1} (ModuleCat.{0} ℤ)

/-- The actual endomorphism object on the native homotopy category of the finite loop. -/
def rationalLoop (n : ℕ) : (loop : SSet.{1}).HomotopyCategory ⥤ Ab :=
  ordinaryLoopDiagram (AsSmall.up.map (ModuleCat.ofHom (rationalDivision n)))

/-- The unique object of the homotopy category of the finite loop. -/
def rootObject : (loop : SSet.{1}).HomotopyCategory :=
  HomotopyCategory.mk loopVertex

/-- The generating endomorphism given by the original loop edge. -/
def rootEndo : rootObject ⟶ rootObject :=
  HomotopyCategory.homMk loopGenerator

/-- The loop diagram takes the rationals at the unique object. -/
theorem rationalLoop_obj (n : ℕ) :
    (rationalLoop n).obj rootObject = AsSmall.up.obj (ModuleCat.of ℤ ℚ) :=
  ordinaryLoopDiagram_obj _

private def rationalLoopCoordinate (n : ℕ) :
    (rationalLoop n).obj rootObject ⟶ AsSmall.up.obj (ModuleCat.of ℤ ℚ) :=
  eqToHom (rationalLoop_obj n)

private theorem rationalLoop_naturality (n : ℕ) :
    (rationalLoop n).map rootEndo ≫ rationalLoopCoordinate n =
      rationalLoopCoordinate n ≫ AsSmall.up.map (ModuleCat.ofHom (rationalDivision n)) := by
  have h := ordinaryLoopDiagram_map (AsSmall.up.map (ModuleCat.ofHom (rationalDivision n)))
  change _ ≫ eqToHom (rationalLoop_obj n) = _
  calc
    _ = eqToHom (rationalLoop_obj n) ≫ (eqToHom (rationalLoop_obj n).symm ≫
        (rationalLoop n).map rootEndo ≫ eqToHom (rationalLoop_obj n)) := by
          rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    _ = _ := congrArg (eqToHom (rationalLoop_obj n) ≫ ·) h

/-- The underlying module of a small abelian group. -/
abbrev moduleDown : Ab ⥤ ModuleCat.{0} ℤ := AsSmall.down

private theorem from_finite_is_zero {F : (loop : SSet.{1}).HomotopyCategory ⥤ Ab}
    {n : ℕ} (hn : 1 < n) (σ : F ⟶ rationalLoop n)
    (hF : Module.Finite ℤ (moduleDown.obj (F.obj rootObject))) :
    (moduleDown.map (σ.app rootObject ≫ rationalLoopCoordinate n)).hom = 0 := by
  let t := (moduleDown.map (F.map rootEndo)).hom
  let f := (moduleDown.map (σ.app rootObject ≫ rationalLoopCoordinate n)).hom
  have h : F.map rootEndo ≫ (σ.app rootObject ≫ rationalLoopCoordinate n) =
      (σ.app rootObject ≫ rationalLoopCoordinate n) ≫
        AsSmall.up.map (ModuleCat.ofHom (rationalDivision n)) := by
    rw [← Category.assoc, σ.naturality, Category.assoc, rationalLoop_naturality, Category.assoc]
  apply linearMap_eq_zero_of_intertwines_rationalDivision hn t f
  intro x
  have hx := congrArg (fun a ↦ (moduleDown.map a).hom x) h
  change f (t x) = rationalDivision n (f x) at hx
  exact hx.trans (rationalDivision_apply n (f x))

private def zeroLoopMap (F : (loop : SSet.{1}).HomotopyCategory ⥤ Ab) : F ⟶ F where
  app a := ⟨0⟩
  naturality a b f := by
    apply ULift.ext
    apply ModuleCat.hom_ext
    ext x
    change 0 = (moduleDown.map (F.map f)).hom 0
    exact (map_zero _).symm

/-- No colimit of loop diagrams whose groups at the loop vertex are finitely generated
is isomorphic to rational division by `n > 1`. The index category is arbitrary. -/
theorem not_isColimit_of_finite {I : Type*} [Category I]
    {F : I ⥤ (loop : SSet.{1}).HomotopyCategory ⥤ Ab} (c : Cocone F)
    {n : ℕ} (hn : 1 < n) (e : c.pt ≅ rationalLoop n)
    (hF : ∀ i, Module.Finite ℤ (moduleDown.obj ((F.obj i).obj rootObject))) :
    IsColimit c → False := by
  intro hc
  let σ (i : I) := c.ι.app i ≫ e.hom
  have hz (i : I) : (σ i).app rootObject = ⟨0⟩ := by
    have h := from_finite_is_zero hn (σ i) (hF i)
    have h' : (σ i).app rootObject ≫ rationalLoopCoordinate n = ⟨0⟩ := by
      apply ULift.ext
      exact ModuleCat.hom_ext h
    have : IsIso (rationalLoopCoordinate n) := by
      unfold rationalLoopCoordinate
      infer_instance
    apply (cancel_mono (rationalLoopCoordinate n)).1
    rw [h']
    apply ULift.ext
    apply ModuleCat.hom_ext
    ext x
    change 0 = (moduleDown.map (rationalLoopCoordinate n)).hom 0
    exact (map_zero _).symm
  have h := hc.hom_ext (f := e.hom) (f' := e.hom ≫ zeroLoopMap (rationalLoop n))
    (fun i ↦ by
      change σ i = c.ι.app i ≫ e.hom ≫ zeroLoopMap (rationalLoop n)
      rw [← Category.assoc]
      ext a
      rw [eq_loopObject a]
      change (σ i).app rootObject = (σ i).app rootObject ≫ ⟨0⟩
      rw [hz i]
      apply ULift.ext
      rfl)
  have he : 𝟙 (rationalLoop n) = zeroLoopMap (rationalLoop n) := by
    apply (cancel_epi e.hom).1
    exact (Category.comp_id _).trans h
  have he' := congrArg
    (fun α ↦ (moduleDown.map (α.app rootObject ≫ rationalLoopCoordinate n)).hom) he
  have h1 := LinearMap.congr_fun he'
    ((moduleDown.map (eqToHom (rationalLoop_obj n).symm)).hom (1 : ℚ))
  change (moduleDown.map (rationalLoopCoordinate n)).hom
    ((moduleDown.map (eqToHom (rationalLoop_obj n).symm)).hom (1 : ℚ)) =
      (moduleDown.map (rationalLoopCoordinate n)).hom 0 at h1
  rw [map_zero] at h1
  change (moduleDown.map
    (eqToHom (rationalLoop_obj n).symm ≫ rationalLoopCoordinate n)).hom (1 : ℚ) = 0 at h1
  rw [rationalLoopCoordinate, eqToHom_trans, eqToHom_refl] at h1
  change (1 : ℚ) = 0 at h1
  exact one_ne_zero h1

private theorem exists_ordinaryCocone {I C : Type u} [SmallCategory I] [SmallCategory C]
    (q : simplicialRightCone (nerve I) ⟶ nerve C) :
    ∃ (F : I ⥤ C) (c : Cocone F), nerveCoconeDiagram c = q := by
  let p : nerveFunctor.obj (Cat.of I) ⟶ nerveFunctor.obj (Cat.of C) :=
    simplicialRightConeDiagram.app (nerve I) ≫ q
  let F := (nerveFunctor.fullyfaithful.preimage p).toFunctor
  have hF : nerveMap F = p := nerveFunctor.fullyfaithful.map_preimage p
  let x := (simplicialUndercategoryVertexEquiv (nerveMap F)).symm ⟨q, hF.symm⟩
  obtain ⟨c, hc⟩ := (nerveEquiv.symm.trans
    (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
      ((nerveCoconeIso F).hom.app (op ⦋0⦌))))).surjective x
  refine ⟨F, c, ?_⟩
  rw [nerveCoconeDiagram_eq_vertexEquiv]
  change (simplicialUndercategoryVertexEquiv (nerveMap F)
    (((nerveCoconeIso F).hom.app (op ⦋0⦌)) (nerveEquiv.symm c))).val = q
  have hc' : ((nerveCoconeIso F).hom.app (op ⦋0⦌)) (nerveEquiv.symm c) = x := hc
  rw [hc']
  dsimp only [x]
  rw [Equiv.apply_symm_apply]

/-- The simplicial set of diagrams from the finite loop to abelian groups. -/
abbrev functionSpaceAb := (ihom (loop : SSet.{1})).obj (nerve Ab)

/-- Decode a vertex of the actual simplicial function space into its ordinary functor. -/
def decode (v : functionSpaceAb _⦋0⦌) : (loop : SSet.{1}).HomotopyCategory ⥤ Ab :=
  nerveEquiv ((functorNerveIso loop (Cat.of Ab)).hom.app (op ⦋0⦌) v)

/-- The original group at the unique vertex of the loop. -/
def underlyingGroup (v : functionSpaceAb _⦋0⦌) : ModuleCat.{0} ℤ :=
  moduleDown.obj ((decode v).obj rootObject)

/-- The vertex describing rational division in the actual loop functor category. -/
def rationalLoopVertex (n : ℕ) : functionSpaceAb _⦋0⦌ :=
  (functorNerveIso loop (Cat.of Ab)).inv.app (op ⦋0⦌) (nerveEquiv.symm (rationalLoop n))

set_option backward.isDefEq.respectTransparency false in
/-- The obstruction uses the simplicial diagram that sends the original quotient edge
to the rational division map. -/
theorem rationalLoopVertex_eq (n : ℕ) :
    rationalLoopVertex n = functionSpaceVertexEquiv loop (nerve Ab)
      (loopDiagram (AsSmall.up.map (ModuleCat.ofHom (rationalDivision n)))) := by
  let e := functorNerveIso loop (Cat.of Ab)
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app (op ⦋0⦌))).injective
  apply nerveEquiv.injective
  change nerveEquiv ((e.inv ≫ e.hom).app (op ⦋0⦌) (nerveEquiv.symm (rationalLoop n))) = _
  rw [e.inv_hom_id]
  change nerveEquiv (nerveEquiv.symm (rationalLoop n)) = _
  exact (nerveEquiv.apply_symm_apply _).trans
    (functorNerveIso_vertex loop (Cat.of Ab)
      (loopDiagram (AsSmall.up.map (ModuleCat.ofHom (rationalDivision n))))).symm

/-- Evaluation at the unique loop vertex computes the underlying group in a literal diagram. -/
theorem underlyingGroup_functionSpaceVertexEquiv (f : loop ⟶ nerve Ab) :
    underlyingGroup (functionSpaceVertexEquiv loop (nerve Ab) f) =
      (AsSmall.down (C := ModuleCat.{0} ℤ)).obj
        (nerveEquiv (f.app (op ⦋0⦌) loopVertex)) := by
  change moduleDown.obj ((nerveEquiv ((functorNerveIso loop (Cat.of Ab)).hom.app _
    (functionSpaceVertexEquiv loop (nerve Ab) f))).obj rootObject) = _
  exact congrArg
    (fun F : (loop : SSet.{1}).HomotopyCategory ⥤ Ab ↦ moduleDown.obj (F.obj rootObject))
    (functorNerveIso_vertex loop (Cat.of Ab) f)

set_option backward.isDefEq.respectTransparency false in
/-- The finite-loop diagram sending the generator to division by `n > 1` is
no filtered colimit of loop diagrams with finitely generated underlying groups. -/
theorem no_filteredColimit {J : SSet.{1}} (hJ : IsKappaFiltered J Cardinal.aleph0.{1})
    {n : ℕ} (hn : 1 < n) (q : simplicialRightCone J ⟶ functionSpaceAb)
    (hq : q.app (op ⦋0⦌) (simplicialRightConeVertex J) = rationalLoopVertex n)
    (hf : ∀ v : J _⦋0⦌, Module.Finite ℤ
      (underlyingGroup ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) v))) :
    ¬ IsColimitDiagram q := by
  intro hcol
  obtain ⟨I, hI, j, _, hj⟩ := exists_cofinal_filteredPoset hJ
  let : PartialOrder I := hI
  let e := functorNerveIso loop (Cat.of Ab)
  have : ((ihom (loop : SSet.{1})).obj (nerveFunctor.obj (Cat.of Ab))).Quasicategory :=
    quasicategory_ihom loop (nerve Ab)
  let q' := simplicialRightConeFunctor.map j ≫ q ≫ e.hom
  have hq' : IsColimitDiagram q' := by
    have hc := (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.hom) q).2 hcol
    exact (hj.isColimitDiagram_reindex_iff (q ≫ e.hom)).2 hc
  obtain ⟨F, c, hc⟩ := exists_ordinaryCocone q'
  have hpt : c.pt = rationalLoop n := by
    have h := (nerveCoconeDiagram_inr c).symm
    change SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt) =
      simplicialRightConePoint.app (nerve I) ≫ nerveCoconeDiagram c at h
    rw [hc] at h
    dsimp only [q'] at h
    apply nerveEquiv.symm.injective
    have hv := congrArg (SSet.yonedaEquiv
      (X := nerve ((loop : SSet.{1}).HomotopyCategory ⥤ Ab)) (n := ⦋0⦌)) h
    have hv₀ := (SSet.yonedaEquiv
      (X := nerve ((loop : SSet.{1}).HomotopyCategory ⥤ Ab)) (n := ⦋0⦌)).apply_symm_apply
      (show (nerve ((loop : SSet.{1}).HomotopyCategory ⥤ Ab)) _⦋0⦌ from nerveEquiv.symm c.pt)
    have hv := hv₀.symm.trans hv
    simp only [SSet.yonedaEquiv_comp] at hv
    change nerveEquiv.symm c.pt = e.hom.app (op ⦋0⦌) (q.app (op ⦋0⦌)
      ((simplicialRightConeFunctor.map j).app (op ⦋0⦌) (simplicialRightConeVertex (nerve I)))) at hv
    rw [simplicialRightConeVertex_map, hq, rationalLoopVertex] at hv
    have he : (e.inv ≫ e.hom).app (op ⦋0⦌) (nerveEquiv.symm (rationalLoop n)) =
        nerveEquiv.symm (rationalLoop n) := by rw [Iso.inv_hom_id]; rfl
    exact hv.trans he
  obtain ⟨hcol'⟩ := (isColimitDiagram_nerveCoconeDiagram_iff c).1 (hc.symm ▸ hq')
  refine not_isColimit_of_finite c hn (eqToIso hpt) ?_ hcol'
  intro i
  have h := nerveCoconeDiagram_inl c
  rw [hc] at h
  dsimp only [q'] at h
  change simplicialRightConeDiagram.app (nerve I) ≫ (simplicialRightConeFunctor.map j ≫ q ≫ e.hom)
    = nerveMap F at h
  rw [← Category.assoc (simplicialRightConeDiagram.app (nerve I)),
    ← simplicialRightConeDiagram.naturality, Category.assoc] at h
  have hh := congrArg (fun f ↦ nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm i))) h
  have hF : nerveEquiv ((nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm i)) = F.obj i :=
    (congrArg nerveEquiv (nerveMap_app_mk₀ F i)).trans (nerveEquiv.apply_symm_apply _)
  have hh := hh.trans hF
  change decode ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌)
    (j.app (op ⦋0⦌) (nerveEquiv.symm i))) = F.obj i at hh
  rw [← hh]
  exact hf _

/-! ### The comparison with the ordinary Ind-completion -/

/-- An additive map to the rationals is linear over the integers for any module structure. -/
private def intLinear {M : Type*} [AddCommGroup M] [Module ℤ M] (f : M →+ ℚ) : M →ₗ[ℤ] ℚ where
  toFun := f
  map_add' := f.map_add
  map_smul' z x := by
    exact (congrArg f (int_smul_eq_zsmul inferInstance z x)).trans
      ((map_zsmul f z x).trans (int_smul_eq_zsmul inferInstance z (f x)).symm)

/-- A loop object with a nonzero injective coordinate to the rationals that intertwines
its endomorphism with division by `n > 1` is no colimit of loop diagrams whose groups
are finitely generated. -/
private theorem not_isColimit_of_coordinate.{v} {L : Type*} [Category L] {r : L}
    (hr : ∀ x : L, x = r) (t : r ⟶ r) {P : L ⥤ ModuleCat.{v} ℤ} {n : ℕ} (hn : 1 < n)
    (g : P.obj r →+ ℚ) (hg : Function.Injective g)
    (hgt : ∀ x, g ((P.map t).hom x) = g x / (n : ℚ)) (x₀ : P.obj r) (hx₀ : g x₀ ≠ 0)
    {I : Type*} [Category I] {F : I ⥤ L ⥤ ModuleCat.{v} ℤ} (c : Cocone F) (e : c.pt ≅ P)
    (hF : ∀ i, Module.Finite ℤ ((F.obj i).obj r)) : IsColimit c → False := by
  intro hc
  have hz (i : I) : c.ι.app i ≫ e.hom = 0 := by
    let σ := c.ι.app i ≫ e.hom
    have h0 : intLinear (g.comp (σ.app r).hom.toAddMonoidHom) = 0 := by
      apply linearMap_eq_zero_of_intertwines_rationalDivision hn ((F.obj i).map t).hom
      intro y
      have h := congrArg (fun φ ↦ φ.hom y) (σ.naturality t)
      change (σ.app r).hom (((F.obj i).map t).hom y) = (P.map t).hom ((σ.app r).hom y) at h
      change g ((σ.app r).hom (((F.obj i).map t).hom y)) = g ((σ.app r).hom y) / (n : ℚ)
      rw [h, hgt]
    ext a y
    obtain rfl := hr a
    apply hg
    have h1 := LinearMap.congr_fun h0 y
    change g ((σ.app a).hom y) = 0 at h1
    change g ((σ.app a).hom y) = g (((0 : (F.obj i) ⟶ P).app a).hom y)
    rw [h1, NatTrans.app_zero, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  have he : e.hom = 0 := hc.hom_ext (fun i ↦ by rw [hz, comp_zero])
  apply hx₀
  have h1 : (𝟙 P : P ⟶ P) = 0 := by rw [← e.inv_hom_id, he, comp_zero]
  have h2 := congrArg (fun φ : P ⟶ P ↦ (φ.app r).hom x₀) h1
  change x₀ = ((0 : P ⟶ P).app r).hom x₀ at h2
  rw [NatTrans.app_zero, ModuleCat.hom_zero, LinearMap.zero_apply] at h2
  rw [h2, map_zero]

/-- The quotient loop's homotopy category has one object. -/
theorem eq_rootObject (x : (loop : SSet.{1}).HomotopyCategory) : x = rootObject :=
  eq_loopObject x

/-- The ordinary Ind-completion of finitely generated abelian groups. -/
abbrev IndFG := Ind (FGModuleCat.{1} ℤ)

/-- Rational division by `n` on the finite loop, as a diagram of abelian groups. -/
@[expose]
def rationalLoopModule (n : ℕ) : (loop : SSet.{1}).HomotopyCategory ⥤ ModuleCat.{1} ℤ :=
  rationalLoop n ⋙ moduleDown ⋙ ModuleCat.uliftFunctor.{1, 0} ℤ

/-- Rational division by `n`, as a loop diagram in the Ind-completion of finitely
generated abelian groups, via the identification of abelian groups with that
Ind-completion. -/
@[expose]
def rationalLoopInd (n : ℕ) : (loop : SSet.{1}).HomotopyCategory ⥤ IndFG :=
  rationalLoopModule n ⋙ AbelianGroupIndCompletion.abelianGroupIndEquivalence.functor

/-- Composing with the Yoneda inclusion of finitely generated abelian groups. -/
abbrev indYonedaLoop :
    ((loop : SSet.{1}).HomotopyCategory ⥤ FGModuleCat.{1} ℤ) ⥤
      ((loop : SSet.{1}).HomotopyCategory ⥤ IndFG) :=
  (Functor.whiskeringRight _ _ _).obj Ind.yoneda

/-- The rational coordinate of the loop diagram at its unique object. -/
def rationalLoopModuleCoordinate (n : ℕ) :
    (rationalLoopModule n).obj rootObject →+ ℚ :=
  AddMonoidHom.mk' (fun x ↦ (moduleDown.map (rationalLoopCoordinate n)).hom (ULift.down x))
    (fun a b ↦ map_add (moduleDown.map (rationalLoopCoordinate n)).hom (ULift.down a) (ULift.down b))

/-- The rational coordinate identifies the group at the loop vertex with the rationals. -/
theorem rationalLoopModuleCoordinate_bijective (n : ℕ) :
    Function.Bijective (rationalLoopModuleCoordinate n) := by
  have hiso : IsIso (rationalLoopCoordinate n) := by
    unfold rationalLoopCoordinate
    infer_instance
  have hb := ConcreteCategory.bijective_of_isIso (moduleDown.map (rationalLoopCoordinate n))
  refine ⟨fun a b hab ↦ congrArg ULift.up (hb.1 hab), fun q ↦ ?_⟩
  obtain ⟨y, hy⟩ := hb.2 (show ↑(ModuleCat.of ℤ ℚ) from q)
  exact ⟨ULift.up y, hy⟩

/-- In the rational coordinate, the loop generator acts by `q ↦ q / n`. -/
theorem rationalLoopModuleCoordinate_map (n : ℕ) (x : (rationalLoopModule n).obj rootObject) :
    rationalLoopModuleCoordinate n (((rationalLoopModule n).map rootEndo).hom x) =
      rationalLoopModuleCoordinate n x / (n : ℚ) := by
  have h := congrArg (fun φ ↦ (moduleDown.map φ).hom (ULift.down x)) (rationalLoop_naturality n)
  change (moduleDown.map ((rationalLoop n).map rootEndo ≫ rationalLoopCoordinate n)).hom
    (ULift.down x) = rationalDivision n
      ((moduleDown.map (rationalLoopCoordinate n)).hom (ULift.down x)) at h
  exact h.trans (rationalDivision_apply n _)

/-- HTT Warning 5.3.5.16: rational division by `n > 1` on the finite loop is not a
colimit (filtered or not) of loop diagrams of finitely generated abelian groups,
included in the Ind-completion by the Yoneda embedding. -/
theorem not_isColimit_indYoneda {I : Type*} [Category I] {n : ℕ} (hn : 1 < n)
    (F : I ⥤ (loop : SSet.{1}).HomotopyCategory ⥤ FGModuleCat.{1} ℤ)
    (c : Cocone (F ⋙ indYonedaLoop)) (e : c.pt ≅ rationalLoopInd n) : IsColimit c → False := by
  intro hc
  let E := AbelianGroupIndCompletion.abelianGroupIndEquivalence.{1}
  let W := (E.symm.congrRight (E := (loop : SSet.{1}).HomotopyCategory)).functor
  have hc' := isColimitOfPreserves W hc
  obtain ⟨x₀, hx₀⟩ := (rationalLoopModuleCoordinate_bijective n).2 1
  refine not_isColimit_of_coordinate eq_rootObject rootEndo hn (rationalLoopModuleCoordinate n)
    (rationalLoopModuleCoordinate_bijective n).1 (rationalLoopModuleCoordinate_map n) x₀
    (by rw [hx₀]; exact one_ne_zero) (W.mapCocone c) (W.mapIso e ≪≫ ?_) (fun i ↦ ?_) hc'
  · exact NatIso.ofComponents
      (fun x ↦ (E.unitIso.app ((rationalLoopModule n).obj x)).symm)
      (fun f ↦ E.unitIso.inv.naturality ((rationalLoopModule n).map f))
  · let X := (F.obj i).obj rootObject
    let iso : ((F ⋙ indYonedaLoop ⋙ W).obj i).obj rootObject ≅ X.obj :=
      E.inverse.mapIso ((AbelianGroupIndCompletion.moduleIndOnGenerators ℤ).app X) ≪≫
        (E.unitIso.app X.obj).symm
    exact Module.Finite.equiv iso.symm.toLinearEquiv

/-- Hence the comparison of Proposition 5.3.5.15 fails for the finite loop: no functor
from the Ind-completion of loop diagrams of finitely generated abelian groups to loop
diagrams in the Ind-completion, extending the Yoneda inclusion and preserving filtered
colimits, is essentially surjective. -/
theorem not_essSurj_of_preservesFilteredColimits
    (Φ : Ind ((loop : SSet.{1}).HomotopyCategory ⥤ FGModuleCat.{1} ℤ) ⥤
      ((loop : SSet.{1}).HomotopyCategory ⥤ IndFG))
    [PreservesFilteredColimits Φ] (α : Ind.yoneda ⋙ Φ ≅ indYonedaLoop) : ¬ Φ.EssSurj := by
  intro hΦ
  let X := Φ.objPreimage (rationalLoopInd 2)
  let P := Ind.presentation X
  let hc := isColimitOfPreserves Φ (colimit.isColimit (P.F ⋙ Ind.yoneda))
  let β : P.F ⋙ indYonedaLoop ≅ (P.F ⋙ Ind.yoneda) ⋙ Φ :=
    Functor.isoWhiskerLeft P.F α.symm ≪≫ (Functor.associator _ _ _).symm
  exact not_isColimit_indYoneda (n := 2) (by norm_num) P.F
    ((Cocone.precompose β.hom).obj (Φ.mapCocone (colimit.cocone (P.F ⋙ Ind.yoneda))))
    (Φ.mapIso (Ind.colimitPresentationCompYoneda X) ≪≫ Φ.objObjPreimageIso _)
    ((IsColimit.precomposeHomEquiv β _).symm hc)

end FiniteLoopIndObstruction

end

end HigherToposTheory
