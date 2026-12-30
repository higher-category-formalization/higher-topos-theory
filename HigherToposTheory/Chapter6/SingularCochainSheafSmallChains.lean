module

public import HigherToposTheory.Chapter6.SingularCochainSheafComparison
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

import all HigherToposTheory.Chapter6.SingularCochainSheafComparison
import all HigherToposTheory.Chapter6.SingularCochainSheafFlasque

import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst

/-!
# The small-chain criterion for the singular cochain comparison

For an open cover the simplicial subcomplex of small simplices gives a
relative chain quotient. Its integral dual is the complex of cochains
vanishing on that cover's small simplices. Acyclicity of the chain quotients
therefore suffices for the global comparison, as in Sella's ordinary-cover
argument (https://arxiv.org/abs/1602.06674).
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.SingularCochainSheaf

/-- The simplicial subset of all simplices that factor through a member of the family. -/
@[expose] def smallSimplexSubcomplex {X : TopCat.{u}} {U : Opens X} {ι : Type*}
    (V : ι → Opens X) (i : ∀ k, V k ⟶ U) :
    (TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).Subcomplex :=
  ⨆ k, SSet.Subcomplex.range (TopCat.toSSet.map ((Opens.toTopCat X).map (i k)))

theorem mem_smallSimplexSubcomplex_iff {X : TopCat.{u}} {U : Opens X} {ι : Type*}
    (V : ι → Opens X) (i : ∀ k, V k ⟶ U) {n : ℕ}
    (a : (TopCat.toSSet.obj ((Opens.toTopCat X).obj U)) _⦋n⦌) :
    a ∈ (smallSimplexSubcomplex V i).obj (op ⦋n⦌) ↔ IsSmallSimplex V i a := by
  rw [smallSimplexSubcomplex, Subfunctor.iSup_obj, Set.mem_iUnion]
  rfl

/-- The actual relative chain complex modulo small simplices is degreewise projective
over the integers, with one summand for each simplex outside the subcomplex. -/
theorem projective_smallSimplexQuotient {X : TopCat.{u}} {U : Opens X} {ι : Type*}
    (V : ι → Opens X) (i : ∀ k, V k ⟶ U) (n : ℕ) :
    Projective ((((smallSimplexSubcomplex V i).pair).chainComplex integers.{u}).X n) := by
  let P := (smallSimplexSubcomplex V i).pair
  have : Projective integers.{u} := ⟨fun {A B} f e _ ↦ by
      obtain ⟨a, ha⟩ := (AddCommGrpCat.epi_iff_surjective e).mp inferInstance (f (ULift.up 1))
      refine ⟨AddCommGrpCat.ofHom (uliftZMultiplesHom A a), ?_⟩
      apply (AddCommGrpCat.uliftZMultiplesAddEquiv B).injective
      change e ((1 : ℤ) • a) = f (ULift.up 1)
      rwa [one_zsmul]⟩
  let f := P.hom.app (op ⦋n⦌)
  let e := (isColimitSigmaConstCokernelCofork integers.{u} f).coconePointUniqueUpToIso
    (P.isColimitCokernelCoforkChainComplexX integers.{u} n)
  apply Projective.of_iso e
  change Projective (∐ fun _ : ((Set.range f)ᶜ : Set _) ↦ integers.{u})
  infer_instance

/-- Pullback from chains modulo the small simplices to raw cochains. -/
@[expose] def smallSimplexQuotientPullback {X : TopCat.{u}} {U : Opens X} {ι : Type*}
    (V : ι → Opens X) (i : ∀ k, V k ⟶ U) :
    integralDual.obj (op ((smallSimplexSubcomplex V i).pair.chainComplex integers.{u})) ⟶
      cochainFunctor.obj (op ((Opens.toTopCat X).obj U)) :=
  integralDual.map ((smallSimplexSubcomplex V i).pair.chainComplexπ integers.{u}).op

theorem smallSimplexQuotientPullback_range {X : TopCat.{u}} {U : Opens X} {ι : Type*}
    (V : ι → Opens X) (i : ∀ k, V k ⟶ U) {n : ℕ}
    (c : (cochainFunctor.obj (op ((Opens.toTopCat X).obj U))).X n) :
    c ∈ Set.range ((smallSimplexQuotientPullback V i).f n) ↔
      ∀ a, IsSmallSimplex V i a → simplexValue c a = 0 := by
  let P := (smallSimplexSubcomplex V i).pair
  let f := (SSet.chainComplexMap P.hom integers.{u}).f n
  let π := (P.chainComplexπ integers.{u}).f n
  change (∃ a, π ≫ a = c) ↔ _
  have heq (c : (P.right.chainComplex integers.{u}).X n ⟶ integers.{u}) :
      f ≫ c = 0 ↔ ∀ a, IsSmallSimplex V i a → simplexValue c a = 0 := by
    constructor
    · intro h a ha
      let b : P.left _⦋n⦌ := ⟨a, (mem_smallSimplexSubcomplex_iff V i a).mpr ha⟩
      have hb := congrArg (fun g : (P.left.chainComplex integers.{u}).X n ⟶ integers.{u} ↦
        (P.left.ιChainComplex b ≫ g).hom (ULift.up 1)) h
      rw [← Category.assoc, comp_zero] at hb
      erw [SSet.ι_chainComplexMap_f] at hb
      exact hb
    · intro h
      apply SSet.chainComplex_hom_ext
      intro b
      apply (AddCommGrpCat.uliftZMultiplesAddEquiv integers.{u}).injective
      let a : P.right _⦋n⦌ := b.val
      have ha := h a ((mem_smallSimplexSubcomplex_iff V i a).mp b.property)
      let g : integers.{u} ⟶ (P.left.chainComplex integers.{u}).X n := P.left.ιChainComplex b
      change (g ≫ f ≫ c).hom (ULift.up 1) =
        (g ≫ (0 : _ ⟶ integers.{u})).hom (ULift.up 1)
      rw [← Category.assoc, comp_zero]
      dsimp only [g]
      erw [SSet.ι_chainComplexMap_f]
      exact ha
  refine Iff.trans ?_ (heq c)
  constructor
  · rintro ⟨a, rfl⟩
    rw [← Category.assoc, P.chainComplex_condition_f, zero_comp]
  · intro h
    let hc := P.isColimitCokernelCoforkChainComplexX integers.{u} n
    exact ⟨hc.desc (CokernelCofork.ofπ c h), Cofork.IsColimit.π_desc hc⟩

private theorem acyclic_integralDual_of_projective
    (K : ChainComplex AddCommGrpCat.{u} ℕ) [∀ n, Projective (K.X n)] (hK : K.Acyclic) :
    (integralDual.obj (op K)).Acyclic := by
  let Z : ChainComplex AddCommGrpCat.{u} ℕ := HomologicalComplex.zero
  have hZ : IsZero Z := HomologicalComplex.isZero_zero
  have : ∀ n, Projective (Z.X n) := fun n ↦ ((eval _ _ n).map_isZero hZ).projective
  have hq : QuasiIso (0 : K ⟶ Z) := by
    rw [quasiIso_iff]
    intro n
    exact (quasiIsoAt_iff_exactAt (0 : K ⟶ Z) n (hK n)).mpr (acyclic_of_isZero Z hZ n)
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective (0 : K ⟶ Z)).mp hq
  have H : Homotopy (0 : K ⟶ K) (𝟙 K) := by
    simpa only [he, zero_comp] using e.homotopyHomInvId
  let D := (preadditiveYoneda.obj integers.{u})
  have HD := (D.mapHomotopy H.op)
  rw [acyclic_iff]
  intro n
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  have hn := HD.homologyMap_eq n
  change homologyMap ((D.mapHomologicalComplex _).map (opFunctor _ _ |>.map (0 : K ⟶ K).op)) n =
    homologyMap ((D.mapHomologicalComplex _).map (opFunctor _ _ |>.map (𝟙 K).op)) n at hn
  rw [op_id, (opFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ)).map_id] at hn
  rw [(D.mapHomologicalComplex (ComplexShape.down ℕ).symm).map_id, homologyMap_id] at hn
  change 𝟙 (((D.mapHomologicalComplex (ComplexShape.down ℕ).symm).obj
    ((opFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ)).obj (op K))).homology n) = 0
  simpa only [op_zero, Functor.map_zero, homologyMap_zero] using hn.symm

private theorem quasiIso_of_acyclic_kernel
    {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L) [Epi f]
    (h : (kernel f).Acyclic) : QuasiIso f := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel (kernelIsKernel f))
      (show Mono (kernel.ι f) from inferInstance) (show Epi f from inferInstance)
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (homologyMap f n) := by
    have hz : homologyMap S.f n = 0 := (h n).isZero_homology.eq_of_src _ _
    exact (ShortComplex.exact_iff_mono _ hz).mp (hS.homology_exact₂ n)
  have he : Epi (homologyMap f n) := by
    have hz : hS.δ n (n + 1) rfl = 0 := (h (n + 1)).isZero_homology.eq_of_tgt _ _
    exact (ShortComplex.exact_iff_epi _ hz).mp
      (hS.homology_exact₃ n (n + 1) rfl)
  exact isIso_of_mono_of_epi _

/-- The small chains theorem for ordinary open covers implies that the natural
comparison is a quasi-isomorphism wherever raw representatives exist. -/
theorem quasiIso_sectionComparison_of_smallSimplexQuotients {X : TopCat.{u}} (U : Opens X)
    [RegularSpace U] [ParacompactSpace U]
    (hcover : ∀ (V : U → Opens X) (i : ∀ x, V x ⟶ U), (∀ x : U, x.val ∈ V x) →
      ((smallSimplexSubcomplex V i).pair.chainComplex integers.{u}).Acyclic) :
    QuasiIso ((sectionComparison X).app (op U)) := by
  let f := (sectionComparison X).app (op U)
  have : Epi f := epi_of_epi_f f (fun n ↦ inferInstance)
  apply quasiIso_of_acyclic_kernel f
  intro n
  let K := kernel f
  let k := kernel.ι f
  let E := eval AddCommGrpCat.{u} (ComplexShape.up ℕ)
  have hk (d : ℕ) : Mono (k.f d) := by change Mono ((E d).map k); infer_instance
  let S := ShortComplex.mk k f (kernel.condition f)
  have hS := S.exact_of_f_is_kernel (kernelIsKernel f)
  have hker (d : ℕ) :
      Function.Exact (k.f d) (f.f d) := by
    exact (ShortComplex.ab_exact_iff_function_exact (S.map (E d))).mp (hS.map (E d))
  rw [exactAt_iff, ShortComplex.ab_exact_iff_ker_le_range]
  intro z hz
  have hn : (ComplexShape.up ℕ).next n = n + 1 := (ComplexShape.up ℕ).next_eq' rfl
  change (K.d n ((ComplexShape.up ℕ).next n)).hom z = 0 at hz
  rw [hn] at hz
  let c := k.f n z
  have hc : f.f n c = 0 := (hker n c).mpr ⟨z, rfl⟩
  obtain ⟨V, i, hV, hsmall⟩ := (sectionComparison_eq_zero_iff_small c).mp hc
  let D := integralDual.obj (op ((smallSimplexSubcomplex V i).pair.chainComplex integers.{u}))
  let g := smallSimplexQuotientPullback V i
  have hg (d : ℕ) : Mono (g.f d) := by
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro a b h
    exact (cancel_epi (((smallSimplexSubcomplex V i).pair.chainComplexπ integers.{u}).f d)).mp h
  obtain ⟨a, ha⟩ := (smallSimplexQuotientPullback_range V i c).mpr hsmall
  have closed : D.d n (n + 1) a = 0 :=
    (AddCommGrpCat.mono_iff_injective (g.f (n + 1))).mp (hg _) (by
      rw [map_zero, ← ConcreteCategory.comp_apply, ← g.comm, ConcreteCategory.comp_apply, ha]
      rw [← ConcreteCategory.comp_apply, k.comm, ConcreteCategory.comp_apply, hz, map_zero])
  have : ∀ d, Projective (((smallSimplexSubcomplex V i).pair.chainComplex integers.{u}).X d) :=
    projective_smallSimplexQuotient V i
  have hD := acyclic_integralDual_of_projective _ (hcover V i hV)
  have hDn := hD n
  rw [exactAt_iff, ShortComplex.ab_exact_iff_ker_le_range] at hDn
  have haClosed : a ∈ ((D.sc n).g.hom).ker := by
    change (D.d n ((ComplexShape.up ℕ).next n)).hom a = 0
    rwa [hn]
  obtain ⟨b, hb⟩ := hDn haClosed
  let m := (ComplexShape.up ℕ).prev n
  let p := g.f m b
  have hp : f.f m p = 0 :=
    (sectionComparison_eq_zero_iff_small p).mpr
      ⟨V, i, hV, (smallSimplexQuotientPullback_range V i p).mp ⟨b, rfl⟩⟩
  obtain ⟨y, hy⟩ := (hker m p).mp hp
  refine ⟨y, (AddCommGrpCat.mono_iff_injective (k.f n)).mp (hk n) ?_⟩
  change k.f n (K.d m n y) = c
  rw [← ConcreteCategory.comp_apply, ← k.comm, ConcreteCategory.comp_apply, hy]
  change (cochainFunctor.obj (op ((Opens.toTopCat X).obj U))).d m n (g.f m b) = c
  rw [← ConcreteCategory.comp_apply, g.comm, ConcreteCategory.comp_apply]
  exact congrArg (g.f n ·) hb |>.trans ha

end HigherToposTheory.SingularCochainSheaf
