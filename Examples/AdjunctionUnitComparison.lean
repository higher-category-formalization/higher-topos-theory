module

import HigherToposTheory.Chapter5.AdjunctionUnitComparison
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.ProductAdjunctions
import HigherToposTheory.Chapter5.AdjunctionUnit
import HigherToposTheory.Chapter3.MarkedPrisms
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import LeanFormalizations.Quasicategories.FinalObjects
import all LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
import HigherToposTheory.Chapter5.AdjunctionUnitExchange
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.Perm

/-!
# Canonical comparisons of left adjoints

## Two left adjoints of a composite

Let `I = Δ[1]` and `P = Δ[0]`. The collapse `I ⟶ P` is left adjoint to the last vertex
`P ⟶ I`, with the explicit unit `unit` which moves the vertex `0` along the edge `0 ⟶ 1`.
A second left adjoint of `last ≫ 𝟙 I` is the composite `𝟙 I ≫ collapse` of the identity
adjunction of `I` with the adjunction of the final vertex `1`
(`isQuasicategoryLeftAdjoint_const_of_isFinal`), whose units are only known to exist. The
composite unit `θ` is their composite in `ho Fun(I, I)`
(`AdjunctionUnitTransformation.IsUnit.exists_natTransHom_comp`). Transporting `θ` along
`last ≫ 𝟙 I = last`, the canonical comparison of the two left adjoints is the unique morphism
`φ : collapse ⟶ 𝟙 I ≫ collapse` of `ho Fun(I, P)` with `unit ≫ last ∘ φ = θ`, and it is an
isomorphism. In this example `ho Fun(I, P)` is a terminal category.

## A comparison which is not the identity

Let `Q` be the nerve of the one-object groupoid `B` of permutations of `Bool`, and let `τ` be the
transposition. Since the group is commutative, every element `c` gives a natural transformation
`𝟭 B ⟶ 𝟭 B` with component `c`, and hence a transformation `η_c` of `𝟙 Q`. Its cylinder is
the nerve of the functor `B × [1] ⥤ B` which multiplies by `c` along the edge `0 ⟶ 1`. Since
`B` is a groupoid, every `η_c` is a unit for the identity adjunction of `Q`. The canonical
comparison of `η_1` and `η_τ` is a morphism `φ : 𝟙 Q ⟶ 𝟙 Q` of `ho Fun(Q, Q)`, and it is not the
identity: otherwise `η_1` and `η_τ` would have the same class, and evaluation at the vertex of `Q`
would identify the identity and `τ` in `ho Q`. So the bijection selects one of at least two
morphisms. The argument that the identity and `τ` differ in `ho Q` follows the test
`LeanFormalizations.CylinderMappingComponentsTests` of the Lean formalizations library.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.AdjunctionUnitComparisonExamples

private abbrev I := (Δ[1] : SSet.{0})
private abbrev P := (Δ[0] : SSet.{0})

private instance : I.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 1
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact quasicategory_of_innerFibration e.hom

private instance : P.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 0
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact quasicategory_of_innerFibration e.hom

private abbrev collapse : I ⟶ P := stdSimplex.isTerminalObj₀.from I
private abbrev last : P ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm 1)

/-- The unit of the walking arrow's collapse sends the initial vertex along its forward edge. -/
private def unit : AdjunctionUnitTransformation collapse last where
  h := HornPrism.retraction MarkedSSet.maxFold
  h₀ := by
    ext ⟨⟨n⟩⟩ : 1
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    change max (x j) 0 = x j
    exact max_eq_left (Fin.zero_le _)
  h₁ := by
    rw [SSet.comp_const]
    ext ⟨⟨n⟩⟩ : 1
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    change max (x j) 1 = 1
    exact max_eq_right (Fin.le_last _)
  rel := ((SSet.Subcomplex.isInitialBot (X := I)).isInitialObj (tensorRight I)).hom_ext _ _

private def terminalOppositeMappingSpace {n : ℕ} (x y : (Δ[n] : SSet.{0}).op _⦋0⦌)
    (h : stdSimplex.obj₀Equiv ((stdSimplex.opIso ⦋n⦌).hom.app (op ⦋0⦌) x) ≤
      stdSimplex.obj₀Equiv ((stdSimplex.opIso ⦋n⦌).hom.app (op ⦋0⦌) y)) :
    IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace x y) := by
  let a := (stdSimplex.opIso.{0} ⦋n⦌).hom
  let sq : IsPullback a a (𝟙 _) (𝟙 _) := IsPullback.of_horiz_isIso ⟨rfl⟩
  let pb := isPullback_rightMappingSpaceMap sq x y
  have hIso : IsIso (rightMappingSpaceMapTo (𝟙 (Δ[n] : SSet.{0}))
      (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y)
      (congrArg (fun k ↦ k.app (op ⦋0⦌) x) sq.w.symm)
      (congrArg (fun k ↦ k.app (op ⦋0⦌) y) sq.w.symm)) := by
    rw [rightMappingSpaceMapTo, rightMappingSpaceMap_id, Category.id_comp]
    infer_instance
  letI := pb.isIso_fst_of_isIso
  have ht : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y)) := by
    simpa only [a, Equiv.symm_apply_apply] using isTerminal_rightMappingSpace_stdSimplex.{0} h
  exact ht.ofIso (asIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap a x y)).symm

private theorem unit_isUnit : unit.IsUnit := by
  intro x y
  let a := unit.mappingSpaceComparison x y
  have hs : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (opObjEquiv.symm y : P.op _⦋0⦌) (opObjEquiv.symm ((collapse).app (op ⦋0⦌) x))) :=
    terminalOppositeMappingSpace _ _ (by exact le_of_eq ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
  have ht : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (opObjEquiv.symm (last.app (op ⦋0⦌) y) : I.op _⦋0⦌) (opObjEquiv.symm x)) :=
    terminalOppositeMappingSpace _ _ (by
      change (0 : Fin 2) ≤ _
      exact Fin.zero_le _)
  have ha : IsIso a := by
    rw [show a = (hs.uniqueUpToIso ht).hom from ht.hom_ext _ _]
    infer_instance
  exact toKanHomotopyCategory.map_isIso a

/-- **The canonical comparison of two left adjoints of a composite.** The explicit unit of
`collapse ⊣ last` and the composite of a unit of the identity adjunction of `I` with a unit of
`collapse ⊣ last` give two units for the right adjoint `last`. The canonical comparison of their
left adjoints `collapse` and `𝟙 I ≫ collapse` is unique and invertible in `ho Fun(I, P)`. -/
example :
    ∃ (ε : AdjunctionUnitTransformation (𝟙 I) (𝟙 I))
      (η : AdjunctionUnitTransformation collapse last)
      (θ : AdjunctionUnitTransformation (𝟙 I ≫ collapse) (last ≫ 𝟙 I)),
      ε.IsUnit ∧ η.IsUnit ∧ θ.IsUnit ∧
      natTransHom ε ≫ natTransHom (η.whiskered (𝟙 I) (𝟙 I)) = natTransHom θ ∧
      ∃ φ : functorHomotopyObj collapse ⟶ functorHomotopyObj (𝟙 I ≫ collapse), IsIso φ ∧
        natTransHom unit ≫ natTransWhiskerRight last rfl rfl φ =
          natTransHom (θ.ofEqRight (Category.comp_id last)) ∧
        ∀ ψ : functorHomotopyObj collapse ⟶ functorHomotopyObj (𝟙 I ≫ collapse),
          natTransHom unit ≫ natTransWhiskerRight last rfl rfl ψ =
            natTransHom (θ.ofEqRight (Category.comp_id last)) → ψ = φ := by
  obtain ⟨ε, hε⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation (𝟙 I) (𝟙 I)).1
    (isQuasicategoryLeftAdjoint_of_iso (Iso.refl I))
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation collapse last).1
    (isQuasicategoryLeftAdjoint_const_of_isFinal isFinal_stdSimplexOne_one)
  obtain ⟨θ, hθ, hcomp⟩ := hε.exists_natTransHom_comp hη
  have hθ' := hθ.ofEqRight (Category.comp_id last)
  obtain ⟨φ, hφ, huniq⟩ := unit_isUnit.existsUnique_comparison (θ.ofEqRight (Category.comp_id last))
  exact ⟨ε, η, θ, hε, hη, hθ, hcomp, φ, unit_isUnit.isIso_comparison hθ' hφ, hφ, huniq⟩

/-! ### A comparison which is not the identity -/

namespace Twisted

open SSet.HomotopyCategory (homMk)

private abbrev G := Equiv.Perm Bool
private abbrev B := SingleObj G
private abbrev pt : B := SingleObj.star _
private abbrev τ : pt ⟶ pt := Equiv.swap false true
private abbrev Q : SSet.{0} := nerve B
private abbrev x : Q _⦋0⦌ := nerveEquiv.symm pt

/-- The group of permutations of `Bool` is commutative. -/
private theorem mul_comm' (a b : G) : a * b = b * a := by decide +revert

/-- The functor `B × [1] ⥤ B` of the natural transformation `𝟭 B ⟶ 𝟭 B` with component `c`. -/
private def twist (c : G) : B × ULift.{0} (Fin 2) ⥤ B where
  obj _ := pt
  map {a b} φ := if a.2.down < b.2.down then φ.1 ≫ (c : pt ⟶ pt) else φ.1
  map_id a := by simp; rfl
  map_comp {a b d} φ ψ := by
    obtain ⟨_, ⟨i⟩⟩ := a
    obtain ⟨_, ⟨j⟩⟩ := b
    obtain ⟨_, ⟨k⟩⟩ := d
    obtain ⟨f, hij⟩ := φ
    obtain ⟨g, hjk⟩ := ψ
    have h₁ : i ≤ j := leOfHom hij
    have h₂ : j ≤ k := leOfHom hjk
    simp only [prod_comp, SingleObj.comp_as_mul]
    revert f g
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> intro (f : G) (g : G)
    · exact (mul_assoc c g f).symm
    · exact (mul_assoc c g f).symm.trans
        ((congrArg (· * f) (mul_comm' c g)).trans (mul_assoc g c f))

/-- Pairs of simplices of two nerves are simplices of the nerve of the product. -/
private def prodNerve (A A' : Type) [Category.{0} A] [Category.{0} A'] :
    nerve A ⊗ nerve A' ⟶ nerve (A × A') where
  app _ := TypeCat.ofHom fun p ↦ p.1.prod' p.2
  naturality _ _ _ := rfl

/-- The cylinder of the transformation with component `c`. -/
private def twistCylinder (c : G) : Q ⊗ Δ[1] ⟶ Q :=
  (Q ◁ (stdSimplex.isoNerve.{0} 1).hom) ≫ prodNerve B (ULift (Fin 2)) ≫ nerveMap (twist c)

/-- At the vertex `0` the cylinder is the identity of `Q`. -/
private theorem twistCylinder_ι₀ (c : G) : SSet.ι₀ ≫ twistCylinder c = 𝟙 Q := by
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro σ
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
  let t := (stdSimplex.isoNerve.{0} 1).hom.app _ (SSet.ι₀.app _ σ).2
  change (twist c).map (X := (σ.obj i, t.obj i)) (Y := (σ.obj j, t.obj j)) (σ.map f, t.map f)
    = eqToHom rfl ≫ σ.map f ≫ eqToHom rfl
  have h (k) : t.obj k = ULift.up 0 := rfl
  dsimp only [twist]
  rw [h, h]
  simp

/-- At the vertex `1` the cylinder is the identity of `Q`. -/
private theorem twistCylinder_ι₁ (c : G) : SSet.ι₁ ≫ twistCylinder c = 𝟙 Q ≫ 𝟙 Q := by
  rw [Category.id_comp]
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro σ
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
  let t := (stdSimplex.isoNerve.{0} 1).hom.app _ (SSet.ι₁.app _ σ).2
  change (twist c).map (X := (σ.obj i, t.obj i)) (Y := (σ.obj j, t.obj j)) (σ.map f, t.map f)
    = eqToHom rfl ≫ σ.map f ≫ eqToHom rfl
  have h (k) : t.obj k = ULift.up 1 := rfl
  dsimp only [twist]
  rw [h, h]
  simp

/-- The transformation `𝟭 B ⟶ 𝟭 B` with component `c`, as a transformation of `Q`. -/
private def twistHomotopy (c : G) : AdjunctionUnitTransformation (𝟙 Q) (𝟙 Q) where
  h := twistCylinder c
  h₀ := twistCylinder_ι₀ c
  h₁ := twistCylinder_ι₁ c
  rel := ((SSet.Subcomplex.isInitialBot (X := Q)).isInitialObj (tensorRight Δ[1])).hom_ext _ _

/-- The component of the transformation at the vertex of `Q` is the edge of `c`. -/
private theorem homEdge_twistHomotopy (c : G) :
    SliceClassification.homEdge (twistHomotopy c) x = nerve.edgeMk (c : pt ⟶ pt) := by
  apply Edge.ext
  have h := congrArg SSet.yonedaEquiv (SliceClassification.homEdge_yoneda (twistHomotopy c) x)
  rw [Equiv.apply_symm_apply] at h
  rw [h, nerve.edgeMk_edge]
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [SSet.yonedaEquiv_comp]
  let p := SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})))
  let σ' : ComposableArrows B 1 := p.1
  let t := (stdSimplex.isoNerve.{0} 1).hom.app (op ⦋1⦌) p.2
  change (twist c).map (X := (σ'.obj 0, t.obj 0)) (Y := (σ'.obj 1, t.obj 1)) (σ'.hom, t.hom) = _
  have h₀ : t.obj 0 = ULift.up 0 := rfl
  have h₁ : t.obj 1 = ULift.up 1 := rfl
  have hσ : σ'.hom = 𝟙 pt := rfl
  dsimp only [twist]
  rw [h₀, h₁, hσ]
  simp

/-- Every edge of the nerve of a groupoid is invertible in the homotopy category. -/
private theorem isIso_homMk {a b : Q _⦋0⦌} (e : Q.Edge a b) : IsIso (homMk e) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨t₁⟩ := (nerve.nonempty_compStruct_iff f (inv f) (𝟙 _)).2 (by simp)
  obtain ⟨t₂⟩ := (nerve.nonempty_compStruct_iff (inv f) f (𝟙 _)).2 (by simp)
  exact ⟨homMk (nerve.edgeMk (inv f)),
    by
      rw [HomotopyCategory.homMk_comp_homMk t₁, nerve.edgeMk_id]
      exact HomotopyCategory.homMk_id _,
    by
      rw [HomotopyCategory.homMk_comp_homMk t₂, nerve.edgeMk_id]
      exact HomotopyCategory.homMk_id _⟩

/-- Every transformation of the identity of `Q` is a unit for the identity adjunction. -/
private theorem twistHomotopy_isUnit (c : G) : (twistHomotopy c).IsUnit :=
  (twistHomotopy c).isUnit_of_isIso ((Category.id_comp (𝟙 Q)).symm ▸ AreHomotopic.refl _)
    (fun _ ↦ isIso_homMk _) (fun _ ↦ isIso_homMk _)

/-- The identity and the transposition are different morphisms of `ho Q`. -/
private theorem homMk_edgeMk_one_ne :
    homMk (nerve.edgeMk (x := pt) (y := pt) (1 : G)) ≠ homMk (nerve.edgeMk τ) := by
  intro h
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff (x₀ := pt) (x₁ := pt) (x₂ := pt)
    (1 : G) (1 : G) (1 : G)).2 (mul_one (1 : G))
  have h' := (HomotopyCategory.homMk_comp_homMk t).trans h
  have h'' := (nerve.nonempty_compStruct_iff _ _ _).1
    (ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h')
  exact Bool.noConfusion (congrArg (fun f : Equiv.Perm Bool ↦ f false) h'')

/-- **A comparison of units which is not the identity.** Let `Q` be the nerve of the group of
permutations of `Bool`, and let `𝟙 Q` be left adjoint to itself. The transformations of `𝟙 Q`
with components the identity and the transposition `τ` are both units. The canonical comparison
`φ : 𝟙 Q ⟶ 𝟙 Q` of `ho Fun(Q, Q)` between them is unique and invertible, and it is not the
identity, so this hom-set has at least two elements. -/
example :
    ∃ η η' : AdjunctionUnitTransformation (𝟙 Q) (𝟙 Q), η.IsUnit ∧ η'.IsUnit ∧
      ∃ φ : functorHomotopyObj (𝟙 Q) ⟶ functorHomotopyObj (𝟙 Q), IsIso φ ∧ φ ≠ 𝟙 _ ∧
        natTransHom η ≫ natTransWhiskerRight (𝟙 Q) rfl rfl φ = natTransHom η' ∧
        ∀ ψ : functorHomotopyObj (𝟙 Q) ⟶ functorHomotopyObj (𝟙 Q),
          natTransHom η ≫ natTransWhiskerRight (𝟙 Q) rfl rfl ψ = natTransHom η' → ψ = φ := by
  obtain ⟨φ, hφ, huniq⟩ := (twistHomotopy_isUnit 1).existsUnique_comparison (twistHomotopy τ)
  refine ⟨twistHomotopy 1, twistHomotopy τ, twistHomotopy_isUnit 1, twistHomotopy_isUnit τ, φ,
    (twistHomotopy_isUnit 1).isIso_comparison (twistHomotopy_isUnit τ) hφ, fun h ↦ ?_, hφ, huniq⟩
  rw [h, natTransWhiskerRight_id] at hφ
  have he := homMk_homEdge_eq_of_natTransHom_eq ((Category.comp_id _).symm.trans hφ) x
  rw [homEdge_twistHomotopy, homEdge_twistHomotopy] at he
  exact homMk_edgeMk_one_ne he

end Twisted

end HigherToposTheory.AdjunctionUnitComparisonExamples
