module

import HigherToposTheory.Chapter5.ConnectiveDerivedRepresentableLocalization
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.Data.ZMod.Basic

/-!
# Examples for connective derived representable localization and Čech/bar criteria

Discriminating witnesses and positive/negative controls for
`HigherToposTheory.Chapter5.ConnectiveDerivedRepresentableLocalization`
(Unit 1 toward HTT Example 5.5.8.21, Hub #4077 / #5354):

1. **Non-surjective normalized quasi-isomorphism witness for `geometric_of_quasiIso`**:
   `vertexSection ⦋1⦌ 0 (const ℤ) : const ℤ ⟶ tensor Δ[1] (const ℤ)` is a normalized
   quasi-isomorphism (`quasiIso_normalizedMooreComplex_vertexSection`), is **strictly not**
   surjective in degree `0` (`not_surjective_vertexSection_zero`, missing the vertex-`1` summand),
   and is nonetheless a simplicial geometric weak equivalence by `geometric_of_quasiIso`
   (discriminating against any degreewise-epimorphism hypothesis).
2. **Negative Čech discriminator (`e : ℤ → ℤ/m` for every `m ≥ 2`, `P = ℤ/m`)**:
   the canonical quotient `intToZMod m : ℤ ⟶ ℤ/m` is an epimorphism (`epi_intToZMod`), so its
   Čech augmentation `(Arrow.mk (intToZMod m)).augmentedCechNerve.hom` is a normalized
   quasi-isomorphism (`quasiIso_intToZMod_cech`). Because `ℤ` is torsion-free, every group
   homomorphism `ℤ/m ⟶ ℤ` is zero (`hom_zmod_int_eq_zero`), so the range of postcomposition by
   `intToZMod m` is `{0}` and misses `𝟙 (ℤ/m)`. By `cechComponents_map`, `geometric_cech_iff`,
   `geometric_stalk_cech_iff`, and `projective_iff_degreeHom_inverts_quasiIso`, both
   `degreeHomMap (ℤ/m)` and `mappingPost (const (ℤ/m))` fail to send this normalized
   quasi-isomorphism to a simplicial geometric weak equivalence, and `¬ Projective (ℤ/m)`.
3. **Positive projective control (`P = ℤ` on `e : ℤ → ℤ/m` and `reducedSphereCopower 1 ℤ`)**:
   `ℤ` is projective in `AddCommGrpCat.{0}`, so `projective_iff_degreeHom_inverts_quasiIso` and
   `projective_iff_stalkMapping_inverts_quasiIso` verify that both `degreeHomMap ℤ` and
   `mappingPost (const ℤ)` send `Č(intToZMod m) ⟶ const (ℤ/m)` and
   `collapse Δ[1] (reducedSphereCopower 1 ℤ)` to simplicial geometric weak equivalences.
4. **Strict simplicial bar criterion witness without `[Projective P]`**:
   in the small abelian category `AsSmall.{1} AddCommGrpCat.{0}`, take the concrete
   **non-projective** object `P := AsSmall.up.obj (AddCommGrpCat.of (ZMod 2))`
   (`not_projective_smallZModTwo`) and the non-constant `W`-inverting Kan functor
   `Z := degreeHomFunctor (AsSmall.up.obj (AddCommGrpCat.of ℤ))`. Then `strict_criterion P` and
   `evaluateBar_weak P Z` show that `barFunctor P` is projectively cofibrant, `barToDegreeHom P`
   is an objectwise geometric weak equivalence, and
   `evaluateBar P Z : Map(barFunctor P, Z) ⟶ Z(const P)` is a simplicial geometric weak
   equivalence without any projectivity hypothesis on `P`.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra SSet
open AlgebraicTopology AlgebraicTopology.NormalizedMooreComplex
open HigherToposTheory
open HigherToposTheory.ConnectiveDerivedProjectiveStalks
open HigherToposTheory.ConnectiveDerivedRepresentableLocalization
open scoped Simplicial

namespace HigherToposTheory.Examples.ConnectiveDerivedRepresentableLocalization

/-! ### 1. Non-surjective normalized quasi-isomorphism witness for `geometric_of_quasiIso` -/

/-- The constant simplicial abelian group at `ℤ`. -/
noncomputable abbrev constInt : SimplicialObject AddCommGrpCat.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (AddCommGrpCat.of ℤ)

/-- Vertex-`0` inclusion `const ℤ ⟶ tensor Δ[1] (const ℤ)`: a normalized quasi-isomorphism that
is not surjective in degree `0`. -/
noncomputable def intVertexZero :
    constInt ⟶ tensor (SSet.stdSimplex.{0}.obj ⦋1⦌) constInt :=
  vertexSection.{1, 0, 0} ⦋1⦌ 0 constInt

/-- `intVertexZero` is a normalized quasi-isomorphism. -/
theorem quasiIso_intVertexZero :
    QuasiIso ((normalizedMooreComplex AddCommGrpCat.{0}).map intVertexZero) :=
  quasiIso_normalizedMooreComplex_vertexSection.{1, 0, 0} ⦋1⦌ constInt

/-- `intVertexZero` is strictly NOT surjective in degree `0`: the element `1 : ℤ` placed in the
vertex-`1` summand does not lie in its image. -/
theorem not_surjective_intVertexZero_zero :
    ¬ Function.Surjective (intVertexZero.app (op ⦋0⦌)) := by
  intro hsurj
  let v0 : (SSet.stdSimplex.{0}.obj ⦋1⦌).obj (op ⦋0⦌) :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  let v1 : (SSet.stdSimplex.{0}.obj ⦋1⦌).obj (op ⦋0⦌) :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  have hne : v0 ≠ v1 := by
    intro h
    have h1 := congrArg (fun x => (SSet.stdSimplex.objEquiv x).toOrderHom 0) h
    exact (by decide : (0 : Fin 2) ≠ 1) h1
  let target : (tensor (SSet.stdSimplex.{0}.obj ⦋1⦌) constInt).obj (op ⦋0⦌) :=
    (Sigma.ι (fun _ : (SSet.stdSimplex.{0}.obj ⦋1⦌).obj (op ⦋0⦌) => AddCommGrpCat.of ℤ) v1) (1 : ℤ)
  obtain ⟨x, hx⟩ := hsurj target
  let proj1 : (tensor (SSet.stdSimplex.{0}.obj ⦋1⦌) constInt).obj (op ⦋0⦌) ⟶
      AddCommGrpCat.of ℤ :=
    Sigma.desc fun σ => if σ = v1 then 𝟙 (AddCommGrpCat.of ℤ) else 0
  have hL : proj1 (intVertexZero.app (op ⦋0⦌) x) = (0 : ℤ) := by
    have hcomp : intVertexZero.app (op ⦋0⦌) ≫ proj1 = 0 := by
      change Sigma.ι (fun _ : (SSet.stdSimplex.{0}.obj ⦋1⦌).obj (op ⦋0⦌) => AddCommGrpCat.of ℤ)
          v0 ≫ proj1 = 0
      rw [Sigma.ι_comp_desc]
      simp [hne]
    simpa using ConcreteCategory.congr_hom hcomp x
  have hR : proj1 target = (1 : ℤ) := by
    have hcomp : Sigma.ι (fun _ : (SSet.stdSimplex.{0}.obj ⦋1⦌).obj (op ⦋0⦌) =>
        AddCommGrpCat.of ℤ) v1 ≫ proj1 = 𝟙 (AddCommGrpCat.of ℤ) := by
      rw [Sigma.ι_comp_desc]
      simp
    simpa [target] using ConcreteCategory.congr_hom hcomp (1 : ℤ)
  rw [hx, hR] at hL
  exact one_ne_zero hL

/-- Despite failing degreewise surjectivity, `intVertexZero` is a simplicial geometric weak
equivalence by `geometric_of_quasiIso`. -/
theorem geometric_intVertexZero :
    simplicialGeometricWeakEquivalences (forgetSimplicialAbMap intVertexZero) := by
  have : QuasiIso ((normalizedMooreComplex AddCommGrpCat.{0}).map intVertexZero) :=
    quasiIso_intVertexZero
  exact geometric_of_quasiIso intVertexZero

/-! ### 2. Negative Čech discriminator: `e : ℤ → ℤ/m` (`m ≥ 2`) tested at `P = ℤ/m` -/

/-- Canonical reduction homomorphism `ℤ ⟶ ℤ/m` in `AddCommGrpCat.{0}`. -/
def intToZMod (m : ℕ) : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod m) :=
  AddCommGrpCat.ofHom (Int.castAddHom (ZMod m))

/-- For `m ≥ 2`, `intToZMod m` is an epimorphism in `AddCommGrpCat.{0}`. -/
instance epi_intToZMod (m : ℕ) [NeZero m] : Epi (intToZMod m) :=
  (AddCommGrpCat.epi_iff_surjective (intToZMod m)).2 (ZMod.intCast_surjective (n := m))

/-- Consequently, the Čech augmentation of `intToZMod m` is a normalized quasi-isomorphism. -/
theorem quasiIso_intToZMod_cech (m : ℕ) [NeZero m] :
    QuasiIso ((normalizedMooreComplex AddCommGrpCat.{0}).map
      (Arrow.mk (intToZMod m)).augmentedCechNerve.hom) :=
  (quasiIso_normalizedMooreComplex_cechAugmentation_iff (intToZMod m)).2 inferInstance

/-- Every group homomorphism `ℤ/m ⟶ ℤ` is zero when `m ≠ 0`. -/
theorem hom_zmod_int_eq_zero (m : ℕ) [NeZero m]
    (f : AddCommGrpCat.of (ZMod m) ⟶ AddCommGrpCat.of ℤ) : f = 0 := by
  ext x
  have hmul : (m : ℤ) * f x = 0 := by
    have hns : m • f x = (0 : ℤ) := by
      rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      exact map_zero f.hom
    simpa [nsmul_eq_mul] using hns
  have hm : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  exact (mul_eq_zero.1 hmul).resolve_left hm

/-- For `m ≥ 2`, `𝟙 (ℤ/m)` does not lie in the image of `Hom(ℤ/m, intToZMod m)`. -/
theorem id_not_mem_range_postcomp_intToZMod (m : ℕ) [Fact (1 < m)] :
    𝟙 (AddCommGrpCat.of (ZMod m)) ∉
      Set.range (fun f : AddCommGrpCat.of (ZMod m) ⟶ AddCommGrpCat.of ℤ => f ≫ intToZMod m) := by
  have : NeZero m := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one Fact.out)⟩
  rintro ⟨f, hf⟩
  dsimp only at hf
  rw [hom_zmod_int_eq_zero m f, Limits.zero_comp] at hf
  have h1 : (0 : ZMod m) = (1 : ZMod m) := by
    simpa using ConcreteCategory.congr_hom hf (1 : ZMod m)
  exact zero_ne_one h1

/-- Negative discriminator via `cechComponents_map`: the map on `π₀` induced by the Čech
augmentation of `intToZMod m` after `degreeHom (ℤ/m)` is not surjective. -/
theorem not_surjective_cechComponents_zmod (m : ℕ) [Fact (1 < m)] :
    ¬ Function.Surjective
      (mapπ₀
        (degreeHomMap (AddCommGrpCat.of (ZMod m))
          (Arrow.mk (intToZMod m)).augmentedCechNerve.hom ≫
          (degreeHomConstIso (AddCommGrpCat.of (ZMod m)) (AddCommGrpCat.of (ZMod m))).hom)) := by
  intro hsurj
  obtain ⟨c, hc⟩ := hsurj
    ((π₀DiscreteKanEquiv (AddCommGrpCat.of (ZMod m) ⟶ AddCommGrpCat.of (ZMod m))).symm
      (𝟙 (AddCommGrpCat.of (ZMod m))))
  have hmem := congrArg (π₀DiscreteKanEquiv _) hc
  rw [Equiv.apply_symm_apply] at hmem
  have hmap := cechComponents_map (AddCommGrpCat.of (ZMod m)) (intToZMod m) c
  exact id_not_mem_range_postcomp_intToZMod m
    ((hmap.symm.trans hmem) ▸
      (cechComponentsEquiv (AddCommGrpCat.of (ZMod m)) (intToZMod m) c).2)

/-- Negative discriminator via `geometric_cech_iff`: `degreeHom (ℤ/m)` does NOT send the Čech
augmentation of `intToZMod m` to a simplicial geometric weak equivalence. -/
theorem not_geometric_degreeHom_zmod_cech (m : ℕ) [Fact (1 < m)] :
    ¬ simplicialGeometricWeakEquivalences
      (degreeHomMap (AddCommGrpCat.of (ZMod m))
        (Arrow.mk (intToZMod m)).augmentedCechNerve.hom) := by
  rw [geometric_cech_iff]
  intro hsurj
  exact id_not_mem_range_postcomp_intToZMod m (hsurj (𝟙 (AddCommGrpCat.of (ZMod m))))

/-- Negative discriminator via `geometric_stalk_cech_iff`: the enriched stalk functor
`mapping (const (ℤ/m))` also fails to invert the Čech augmentation of `intToZMod m`. -/
theorem not_geometric_stalkMapping_zmod_cech (m : ℕ) [Fact (1 < m)] :
    ¬ simplicialGeometricWeakEquivalences
      (mappingPost.{1, 0, 0} (X := (Functor.const SimplexCategoryᵒᵖ).obj (AddCommGrpCat.of (ZMod m)))
        (Arrow.mk (intToZMod m)).augmentedCechNerve.hom) := by
  rw [geometric_stalk_cech_iff]
  intro hsurj
  exact id_not_mem_range_postcomp_intToZMod m (hsurj (𝟙 (AddCommGrpCat.of (ZMod m))))

/-- Negative projectivity conclusion via `projective_iff_degreeHom_inverts_quasiIso`: `ℤ/m` is not
projective in `AddCommGrpCat.{0}` for any `m ≥ 2`. -/
theorem not_projective_zmod (m : ℕ) [Fact (1 < m)] :
    ¬ Projective (AddCommGrpCat.of (ZMod m)) := by
  have : NeZero m := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one Fact.out)⟩
  rw [projective_iff_degreeHom_inverts_quasiIso]
  intro h
  exact not_geometric_degreeHom_zmod_cech m
    (h (Arrow.mk (intToZMod m)).augmentedCechNerve.hom (quasiIso_intToZMod_cech m))

/-- Concrete `m = 2` specialization (`e : ℤ → ℤ/2`). -/
example :
    ¬ simplicialGeometricWeakEquivalences
      (degreeHomMap (AddCommGrpCat.of (ZMod 2))
        (Arrow.mk (intToZMod 2)).augmentedCechNerve.hom) :=
  not_geometric_degreeHom_zmod_cech 2

/-- Concrete `m = 3` specialization (`e : ℤ → ℤ/3`). -/
example : ¬ Projective (AddCommGrpCat.of (ZMod 3)) :=
  not_projective_zmod 3

/-! ### 3. Positive projective control: `P = ℤ` -/

/-- `ℤ` is projective in `AddCommGrpCat.{0}`. -/
instance projective_int : Projective (AddCommGrpCat.of ℤ) where
  factors {E X} f e _ := by
    obtain ⟨b, hb⟩ := (AddCommGrpCat.epi_iff_surjective e).1 inferInstance (f.hom 1)
    refine ⟨AddCommGrpCat.ofHom (zmultiplesHom E b), ?_⟩
    ext
    simpa [zmultiplesHom] using hb

/-- Positive control: `degreeHom ℤ` sends the Čech augmentation of `intToZMod m` to a simplicial
geometric weak equivalence. -/
theorem geometric_degreeHom_int_cech (m : ℕ) [NeZero m] :
    simplicialGeometricWeakEquivalences
      (degreeHomMap (AddCommGrpCat.of ℤ)
        (Arrow.mk (intToZMod m)).augmentedCechNerve.hom) :=
  (projective_iff_degreeHom_inverts_quasiIso (AddCommGrpCat.of ℤ)).1 inferInstance
    _ (quasiIso_intToZMod_cech m)

/-- Positive control: the enriched stalk functor `mapping (const ℤ)` sends the Čech augmentation of
`intToZMod m` to a simplicial geometric weak equivalence. -/
theorem geometric_stalkMapping_int_cech (m : ℕ) [NeZero m] :
    simplicialGeometricWeakEquivalences
      (mappingPost.{1, 0, 0} (X := (Functor.const SimplexCategoryᵒᵖ).obj (AddCommGrpCat.of ℤ))
        (Arrow.mk (intToZMod m)).augmentedCechNerve.hom) :=
  (projective_iff_stalkMapping_inverts_quasiIso (AddCommGrpCat.of ℤ)).1 inferInstance
    _ (quasiIso_intToZMod_cech m)

/-- Positive control on a moving higher-degree normalized quasi-isomorphism: `degreeHom ℤ` inverts
`collapse Δ[1] (reducedSphereCopower 1 ℤ)`. -/
theorem geometric_degreeHom_int_collapse_circle :
    simplicialGeometricWeakEquivalences
      (degreeHomMap (AddCommGrpCat.of ℤ)
        (collapse (SSet.stdSimplex.{0}.obj ⦋1⦌) (reducedSphereCopower 1 (AddCommGrpCat.of ℤ)))) :=
  (projective_iff_degreeHom_inverts_quasiIso (AddCommGrpCat.of ℤ)).1 inferInstance
    _ (quasiIso_normalizedMooreComplex_collapse ⦋1⦌ (reducedSphereCopower 1 (AddCommGrpCat.of ℤ)))

/-! ### 4. Strict simplicial bar criterion witness without `[Projective P]` -/

/-- A concrete small abelian category equivalent to `AddCommGrpCat.{0}`. -/
abbrev SmallAb : Type 1 := AsSmall.{1} AddCommGrpCat.{0}

/-- The non-projective object `ℤ/2` inside `SmallAb`. -/
abbrev smallZModTwo : SmallAb := AsSmall.up.obj (AddCommGrpCat.of (ZMod 2))

/-- The projective object `ℤ` inside `SmallAb`. -/
abbrev smallInt : SmallAb := AsSmall.up.obj (AddCommGrpCat.of ℤ)

/-- Canonical equivalence `AddCommGrpCat.{0} ≌ SmallAb`. -/
abbrev smallAbEquiv : AddCommGrpCat.{0} ≌ SmallAb :=
  AsSmall.equiv.{0, 1, 1}

/-- `smallInt` is projective in `SmallAb`. -/
instance projective_smallInt : Projective smallInt where
  factors {E X} f e he := by
    have : Epi (smallAbEquiv.inverse.map e) := inferInstance
    obtain ⟨g, hg⟩ := Projective.factors (P := AddCommGrpCat.of ℤ)
      (smallAbEquiv.inverse.map f) (smallAbEquiv.inverse.map e)
    refine ⟨smallAbEquiv.functor.map g, ?_⟩
    apply smallAbEquiv.inverse.map_injective
    exact hg

/-- `smallZModTwo` is NOT projective in `SmallAb`. -/
theorem not_projective_smallZModTwo : ¬ Projective smallZModTwo := by
  intro hP
  apply not_projective_zmod 2
  refine ⟨fun {E X} f e he => ?_⟩
  have : Epi (smallAbEquiv.functor.map e) := inferInstance
  obtain ⟨g, hg⟩ := Projective.factors (P := smallZModTwo)
    (smallAbEquiv.functor.map f) (smallAbEquiv.functor.map e)
  refine ⟨smallAbEquiv.inverse.map g, ?_⟩
  have h := congrArg smallAbEquiv.inverse.map hg
  rw [Functor.map_comp] at h
  exact h

/-- Non-constant objectwise-Kan `W`-inverting functor `Z := degreeHomFunctor smallInt` on
`SimplicialObject SmallAb`, evaluated by `barFunctor smallZModTwo` for the **non-projective**
object `smallZModTwo`: `evaluateBar_weak` holds without `[Projective smallZModTwo]`. -/
theorem strict_bar_nonprojective_witness :
    letI := projectiveKanQuillenModelCategory (SimplicialObject SmallAb)
    IsCofibrant (barFunctor smallZModTwo) ∧
      (∀ X : SimplicialObject SmallAb,
        simplicialGeometricWeakEquivalences ((barToDegreeHom smallZModTwo).app X)) ∧
      simplicialGeometricWeakEquivalences
        (evaluateBar smallZModTwo (degreeHomFunctor smallInt)) := by
  obtain ⟨hcof, hbar, heval⟩ := strict_criterion smallZModTwo
  refine ⟨hcof, hbar, heval (degreeHomFunctor smallInt)
    (fun X => degreeHom_kanComplex smallInt X)
    (fun X Y f hf => (projective_iff_degreeHom_inverts_quasiIso smallInt).1 inferInstance f hf)⟩

end HigherToposTheory.Examples.ConnectiveDerivedRepresentableLocalization
