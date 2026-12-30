module

public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.OpenCoverSheafTower
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.SubterminalTowerDescent

import HigherToposTheory.Chapter2.JoyalFibrancy
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.NatSpineCofinality
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.RTopMappingSpaces
import HigherToposTheory.Chapter7.RTopMembership
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexUnions
import all HigherToposTheory.Chapter2.JoyalModelCategory
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter4.StrictKanLimitCones
import all HigherToposTheory.Chapter6.LeftExactInfinityCategories
import all HigherToposTheory.Chapter6.LTopLimits
import all HigherToposTheory.Chapter6.LTopSubcategory
import all HigherToposTheory.Chapter7.OpenCoverSheafTower
import all HigherToposTheory.Chapter7.PosetConeCofinality
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# Open-interior exhaustion sheaf descent (Corrected HTT Proposition 7.1.5.8)

This module proves the **unconditional open-interior exhaustion form of HTT Proposition 7.1.5.8**
(April 9, 2017, [PDF p. 728](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=728),
printed p. 710), bypassing the refuted Kan-fibration lemma HTT 7.1.5.7 (Hub `#3281`, `#3583`),
paracompactness, `PullbackToposHypothesis` (HTT 6.3.2.2(1)), and the global antiequivalence
`LTop ≃ RTopᵒᵖ` (HTT 6.3.1.8).

Let `X` be a small topological space and let `A : ℕ → Set X` be a monotone sequence covering `X`
with the **open-interior exhaustion** property `∀ n, A n ⊆ interior (A (n + 1))` (which holds, for
instance, for every compact exhaustion of a locally compact σ-compact space such as
`ℝ = ⋃_n [-n, n]`, and for every increasing open cover).

1. **Topological colimit and subterminal descent (Section 1)**:
   - `isOpen_iff_preimage_of_subset_interior_succ`: `(A, hA)` automatically satisfies hypothesis (2)
     of HTT Proposition 7.1.5.8 (`IsOpen U ↔ ∀ n, IsOpen (Subtype.val ⁻¹' U)`).
   - `nonempty_isColimit_subsetTowerCocone_of_subset_interior_succ`: `X` is the topological
     sequential colimit `colim_n A_n` in `TopCat` (HTT Remark 7.1.5.9).
   - `restrictionOrderIso_of_subset_interior_succ`: subterminal/open-lattice descent
     `Opens X ≃o Subterminal.Family A hA`.

2. **Strict `rTop.{u}` direct-image cocone and cofinal interleaving (Section 2)**:
   - `isCofinal_nerveMap_monotone_unbounded`: every monotone unbounded `f : ℕ → ℕ` induces a
     cofinal map `nerve (ULift ℕ) ⟶ nerve (ULift ℕ)`.
   - `sheafDirectImageTowerCocone A hA`: the strict direct-image cocone
     `simplicialRightCone (nerve (ULift.{u + 2} ℕ)) ⟶ rTop.{u}` with stages `Shv(A n)` and apex
     `Shv(X)`.
   - `isColimitDiagram_sheafDirectImageTowerCocone_iff_interior`: by cofinal interleaving of
     `interior (A n) ⊆ A n ⊆ interior (A (n + 1))`, the direct-image cocone `Shv(A_•) → Shv(X)` is
     a colimit diagram in `rTop.{u}` (resp. `largeCatInfinity.{u}`) if and only if the open
     direct-image cocone `Shv(interior (A_•)) → Shv(X)` is.

3. **Interleaved cone extension and unconditional `LTop` / `Cat̂∞` limit for `Shv(A_n)` (Sections 3–4)**:
   - On `nerve TowerConePoset`, we glue the even open-cover cone `qOpen` on `{apex, 2n}` with
     `Λ[3, 1]`-filled 3-simplices `τ_n = (X, U_{n+1}, A_n, U_n)` along `S = evenConeSub ⊔ ⨆ n, cellSub n`,
     prove `categoricalEquivalences S.ι` via Joyal trivial cofibrations (`d₁ ∪ d₃ ↪ Δ[3]` is 2-step
     inner anodyne; `evenSpineConeSub ↪ evenConeSub` is a Joyal trivial cofibration), extend to
     `nerve TowerConePoset ⟶ LTop.{u}`, and restrict cofinally to odd stages.
   - `exists_isLimitDiagram_exhaustionSheafCone_LTop`: for **every** open-interior exhaustion
     `(A, hA, hCov, hInt)` of **every** small topological space `X`, there exists a cone
     `qA : simplicialLeftCone (nerve NatTower.{u + 2}) ⟶ LTop.{u}` that is **unconditionally a
     limit diagram in both `LTop.{u}` and `largeCatInfinity.{u}`**, with apex `Shv(X)`, stages
     `Shv(A n)`, cone legs `sheafPullback (A n ↪ X)`, and step transitions homotopic to
     `sheafPullback (A n ↪ A (n + 1))`.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite Set SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open HigherToposTheory.OpenCoverSheafTower HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.TopologicalTowerProducts
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ExhaustionSheafColimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Open-interior exhaustions — topology and subterminal descent -/

section OpenInteriorTopology

variable {X : Type v} [TopologicalSpace X]

/-- The open interior `interior (A n)` as a bundled `Opens X`. -/
@[expose] def interiorStage (A : ℕ → Set X) (n : ℕ) : Opens X :=
  ⟨interior (A n), isOpen_interior⟩

theorem monotone_interiorStage {A : ℕ → Set X} (hA : Monotone A) :
    Monotone (interiorStage A) :=
  fun _ _ h ↦ interior_mono (hA h)

theorem iUnion_interiorStage {A : ℕ → Set X} (hCov : (⋃ n, A n) = Set.univ)
    (hInt : ∀ n, A n ⊆ interior (A (n + 1))) :
    (⋃ n, (interiorStage A n : Set X)) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 (hCov.symm ▸ Set.mem_univ x)
  exact ⟨n + 1, hInt n hxn⟩

/-- Every open-interior exhaustion automatically satisfies hypothesis (2) of HTT Proposition 7.1.5.8:
a subset of `X` is open if and only if its restriction to every stage `A n` is open. -/
theorem isOpen_iff_preimage_of_subset_interior_succ {A : ℕ → Set X}
    (hCov : (⋃ n, A n) = Set.univ) (hInt : ∀ n, A n ⊆ interior (A (n + 1))) (U : Set X) :
    IsOpen U ↔ ∀ n, IsOpen ((Subtype.val : A n → X) ⁻¹' U) := by
  refine ⟨fun hU _ ↦ hU.preimage continuous_subtype_val, fun h ↦ ?_⟩
  rw [isOpen_iff_forall_mem_open]
  intro x hxU
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 (hCov.symm ▸ Set.mem_univ x)
  obtain ⟨W, hWopen, hWeq⟩ := isOpen_induced_iff.1 (h (n + 1))
  refine ⟨W ∩ interior (A (n + 1)), ?_, hWopen.inter isOpen_interior, ?_⟩
  · rintro y ⟨hyW, hyInt⟩
    have hyA : y ∈ A (n + 1) := interior_subset hyInt
    have hyPre : (⟨y, hyA⟩ : A (n + 1)) ∈ (Subtype.val : A (n + 1) → X) ⁻¹' W := hyW
    rw [hWeq] at hyPre
    exact hyPre
  · refine ⟨?_, hInt n hxn⟩
    have hxA : x ∈ A (n + 1) := interior_subset (hInt n hxn)
    have hxPre : (⟨x, hxA⟩ : A (n + 1)) ∈ (Subtype.val : A (n + 1) → X) ⁻¹' U := hxU
    rw [← hWeq] at hxPre
    exact hxPre

/-- Every open-interior exhaustion exhibits `X` as the topological sequential colimit
`colim_n A_n` in `TopCat` (HTT Remark 7.1.5.9). -/
theorem nonempty_isColimit_subsetTowerCocone_of_subset_interior_succ {A : ℕ → Set X}
    (hA : Monotone A) (hCov : (⋃ n, A n) = Set.univ) (hInt : ∀ n, A n ⊆ interior (A (n + 1))) :
    Nonempty (IsColimit (subsetTowerCocone A hA)) :=
  (subsetTowerCocone_isColimit_iff A hA).2
    ⟨hCov, isOpen_iff_preimage_of_subset_interior_succ hCov hInt⟩

/-- Subterminal/open-lattice descent for an open-interior exhaustion: `Opens X ≃o Family A hA`. -/
@[expose] def restrictionOrderIso_of_subset_interior_succ {A : ℕ → Set X}
    (hA : Monotone A) (hCov : (⋃ n, A n) = Set.univ) (hInt : ∀ n, A n ⊆ interior (A (n + 1))) :
    Opens X ≃o Subterminal.Family A hA :=
  Subterminal.restrictionOrderIso A hA hCov
    (isOpen_iff_preimage_of_subset_interior_succ hCov hInt)

/-- The interleaved sequence `2n ↦ interior (A n)`, `2n + 1 ↦ A n`. -/
@[expose] def interleavedExhaustion (A : ℕ → Set X) (k : ℕ) : Set X :=
  if k % 2 = 0 then interior (A (k / 2)) else A (k / 2)

theorem interleavedExhaustion_even (A : ℕ → Set X) (n : ℕ) :
    interleavedExhaustion A (2 * n) = interior (A n) := by
  simp [interleavedExhaustion]

theorem interleavedExhaustion_odd (A : ℕ → Set X) (n : ℕ) :
    interleavedExhaustion A (2 * n + 1) = A n := by
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [interleavedExhaustion, hmod, hdiv]

theorem monotone_interleavedExhaustion {A : ℕ → Set X}
    (hInt : ∀ n, A n ⊆ interior (A (n + 1))) :
    Monotone (interleavedExhaustion A) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have h2n : n + n = 2 * n := by omega
    rw [h2n, interleavedExhaustion_even, interleavedExhaustion_odd]
    exact interior_subset
  · have h2n2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [h2n2, interleavedExhaustion_odd, interleavedExhaustion_even]
    exact hInt n

end OpenInteriorTopology

/-! ### Section 2: Cofinal unbounded reindexing and `rTop` direct-image cocone interleaving -/

section RTopInterleaving

/-- Lift a monotone function `f : ℕ → ℕ` to a functor `ULift.{v} ℕ ⥤ ULift.{v} ℕ`. -/
@[expose] def uliftMonotoneFunctor {f : ℕ → ℕ} (hf : Monotone f) :
    ULift.{v} ℕ ⥤ ULift.{v} ℕ where
  obj n := ULift.up (f n.down)
  map h := homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 (hf (ULift.up_le.1 (leOfHom h))))

/-- Every monotone unbounded map `f : ℕ → ℕ` induces a cofinal map
`nerve (ULift.{v} ℕ) ⟶ nerve (ULift.{v} ℕ)`. -/
theorem isCofinal_nerveMap_monotone_unbounded {f : ℕ → ℕ} (hf : Monotone f)
    (hunb : ∀ m : ℕ, ∃ n : ℕ, m ≤ f n) :
    IsCofinal (nerveMap (uliftMonotoneFunctor.{v} hf)) := by
  refine isCofinal_nerveMap_of_directed _ (fun d ↦ ?_) (fun d ↦ .inl fun a₁ a₂ ⟨f₁⟩ _ ↦ ?_)
  · obtain ⟨n, hn⟩ := hunb d.down
    exact ⟨ULift.up n, ⟨homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 hn)⟩⟩
  · have h₁ : d.down ≤ f a₁.down := ULift.up_le.1 (leOfHom f₁)
    refine ⟨ULift.up (max a₁.down a₂.down),
      ⟨homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 (h₁.trans (hf (le_max_left _ _))))⟩,
      ⟨homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 (le_max_left _ _))⟩,
      ⟨homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 (le_max_right _ _))⟩⟩

/-- Even reindexing `n ↦ 2 * n` on `ULift.{v} ℕ`. -/
@[expose] def evenNatFunctor : ULift.{v} ℕ ⥤ ULift.{v} ℕ :=
  uliftMonotoneFunctor.{v} (f := fun n ↦ 2 * n) fun _ _ h ↦ Nat.mul_le_mul_left 2 h

/-- Odd reindexing `n ↦ 2 * n + 1` on `ULift.{v} ℕ`. -/
@[expose] def oddNatFunctor : ULift.{v} ℕ ⥤ ULift.{v} ℕ :=
  uliftMonotoneFunctor.{v} (f := fun n ↦ 2 * n + 1) fun _ _ h ↦
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1

theorem isCofinal_nerveMap_evenNatFunctor :
    IsCofinal (nerveMap evenNatFunctor.{v}) :=
  isCofinal_nerveMap_monotone_unbounded (f := fun n ↦ 2 * n)
    (fun _ _ h ↦ Nat.mul_le_mul_left 2 h) (fun m ↦ ⟨m, by omega⟩)

theorem isCofinal_nerveMap_oddNatFunctor :
    IsCofinal (nerveMap oddNatFunctor.{v}) :=
  isCofinal_nerveMap_monotone_unbounded (f := fun n ↦ 2 * n + 1)
    (fun _ _ h ↦ Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1) (fun m ↦ ⟨m, by omega⟩)

/-- The cocone poset with stages `stage n` ordered by `n.down ≤ m.down` and a top element `apex`. -/
inductive TowerCoconePoset : Type v where
  | stage (n : ULift.{v} ℕ)
  | apex

instance : PartialOrder TowerCoconePoset.{v} where
  le a b := match a, b with
    | _, .apex => True
    | .apex, .stage _ => False
    | .stage m, .stage n => m.down ≤ n.down
  le_refl a := by
    cases a with
    | stage _ => exact le_rfl
    | apex => trivial
  le_trans a b c hab hbc := by
    cases c with
    | apex => trivial
    | stage n =>
      cases b with
      | apex => exact False.elim hbc
      | stage k =>
        cases a with
        | apex => exact False.elim hab
        | stage m => exact le_trans hab hbc
  le_antisymm a b hab hba := by
    cases a with
    | apex =>
      cases b with
      | apex => rfl
      | stage _ => exact False.elim hab
    | stage m =>
      cases b with
      | apex => exact False.elim hba
      | stage n => exact congrArg TowerCoconePoset.stage (ULift.ext (le_antisymm hab hba))

/-- Inclusion `ULift.{v} ℕ ⥤ TowerCoconePoset.{v}`. -/
@[expose] def towerCoconeIncl : ULift.{v} ℕ ⥤ TowerCoconePoset.{v} where
  obj n := .stage n
  map f := homOfLE (X := TowerCoconePoset.{v}) (ULift.up_le.1 (leOfHom f))

/-- The cocone in `TowerCoconePoset.{v}` with apex `.apex`. -/
@[expose] def towerCoconeInPoset : Cocone towerCoconeIncl.{v} where
  pt := (.apex : TowerCoconePoset.{v})
  ι :=
    { app _ := homOfLE (X := TowerCoconePoset.{v}) trivial
      naturality _ _ _ := Subsingleton.elim _ _ }

/-- Functor out of `Join A (Discrete PUnit)` induced by a cocone. -/
@[expose] def coconeJoinFunctor {A C : Type v} [SmallCategory A] [SmallCategory C]
    {G : A ⥤ C} (t : Cocone G) : Join A (Discrete PUnit.{v + 1}) ⥤ C :=
  Join.mkFunctor G ((Functor.const _).obj t.pt)
    { app x := t.ι.app x.1
      naturality _ _ f := by
        change G.map f.1 ≫ t.ι.app _ = t.ι.app _ ≫ 𝟙 t.pt
        exact (t.w f.1).trans (Category.comp_id _).symm }

/-- Right-cone nerve map associated to an ordinary cocone. -/
@[expose] def nerveRightCone {A C : Type v} [SmallCategory A] [SmallCategory C]
    {G : A ⥤ C} (t : Cocone G) :
    simplicialRightCone (nerve A) ⟶ nerve C :=
  simplicialJoinBifunctor.map (𝟙 (nerve A) ×ₘ nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1})) ≫
    (nerveJoinIso A (Discrete PUnit.{v + 1})).inv ≫ nerveMap (coconeJoinFunctor t)

/-- Extend a monotone `f : ULift ℕ ⥤ ULift ℕ` to `TowerCoconePoset ⥤ TowerCoconePoset` fixing
`apex`. -/
private def coconePosetReindex {f : ℕ → ℕ} (hf : Monotone f) :
    TowerCoconePoset.{v} ⥤ TowerCoconePoset.{v} where
  obj x := match x with
    | .stage n => .stage (ULift.up (f n.down))
    | .apex => .apex
  map {x y} h := match x, y, h with
    | _, .apex, _ => homOfLE (X := TowerCoconePoset.{v}) trivial
    | .stage m, .stage n, h =>
      have hmn : (TowerCoconePoset.stage m) ≤ (TowerCoconePoset.stage n) := leOfHom h
      homOfLE (X := TowerCoconePoset.{v}) (hf hmn)
    | .apex, .stage _, h => False.elim (leOfHom h)

private theorem nerveMap_id_eq (C : Type v) [SmallCategory C] :
    nerveMap (𝟭 C) = 𝟙 (nerve C) := by
  apply SSet.hom_ext; intro _; rfl

private theorem nerveMap_comp_eq {A B C : Type v} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] (F : A ⥤ B) (G : B ⥤ C) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := by
  apply SSet.hom_ext; intro _; rfl

private theorem nerveRightCone_reindex {f : ℕ → ℕ} (hf : Monotone f) :
    simplicialJoinBifunctor.map (nerveMap (uliftMonotoneFunctor.{v} hf) ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
        nerveRightCone towerCoconeInPoset.{v} =
      nerveRightCone towerCoconeInPoset.{v} ≫ nerveMap (coconePosetReindex.{v} hf) := by
  unfold nerveRightCone
  have h1 : simplicialJoinBifunctor.map (nerveMap (uliftMonotoneFunctor.{v} hf) ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      simplicialJoinBifunctor.map (𝟙 (nerve (ULift.{v} ℕ)) ×ₘ
        nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1})) =
      simplicialJoinBifunctor.map (𝟙 (nerve (ULift.{v} ℕ)) ×ₘ
        nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1})) ≫
      simplicialJoinBifunctor.map (nerveMap (uliftMonotoneFunctor.{v} hf) ×ₘ
        𝟙 (nerve (Discrete PUnit.{v + 1}))) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have h2 : simplicialJoinBifunctor.map (nerveMap (uliftMonotoneFunctor.{v} hf) ×ₘ
        𝟙 (nerve (Discrete PUnit.{v + 1}))) ≫
      (nerveJoinIso (ULift.{v} ℕ) (Discrete PUnit.{v + 1})).inv =
      (nerveJoinIso (ULift.{v} ℕ) (Discrete PUnit.{v + 1})).inv ≫
      nerveMap (Join.mapPair (uliftMonotoneFunctor.{v} hf) (𝟭 (Discrete PUnit.{v + 1}))) := by
    have hNat := nerveJoinIso_naturality (uliftMonotoneFunctor.{v} hf) (𝟭 (Discrete PUnit.{v + 1}))
    rw [nerveMap_id_eq] at hNat
    rw [Iso.comp_inv_eq, Category.assoc, hNat, Iso.inv_hom_id_assoc]
    rfl
  have h3 : Join.mapPair (uliftMonotoneFunctor.{v} hf) (𝟭 (Discrete PUnit.{v + 1})) ⋙
        coconeJoinFunctor towerCoconeInPoset.{v} =
      coconeJoinFunctor towerCoconeInPoset.{v} ⋙ coconePosetReindex.{v} hf := by
    refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) fun x y g ↦ ?_
    cases x with
    | left _ =>
      cases y with
      | left _ => exact Subsingleton.elim _ _
      | right _ => exact Subsingleton.elim _ _
    | right _ =>
      cases y with
      | left _ => exact PEmpty.elim g
      | right _ => exact Subsingleton.elim _ _
  have hMapComp : nerveMap (Join.mapPair (uliftMonotoneFunctor.{v} hf) (𝟭 (Discrete PUnit.{v + 1}))) ≫
        nerveMap (coconeJoinFunctor towerCoconeInPoset.{v}) =
      nerveMap (coconeJoinFunctor towerCoconeInPoset.{v}) ≫
        nerveMap (coconePosetReindex.{v} hf) := by
    rw [nerveMap_comp_eq, nerveMap_comp_eq, h3]
  calc
    simplicialJoinBifunctor.map (nerveMap (uliftMonotoneFunctor.{v} hf) ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
        simplicialJoinBifunctor.map (𝟙 (nerve (ULift.{v} ℕ)) ×ₘ
          nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1})) ≫
        (nerveJoinIso (ULift.{v} ℕ) (Discrete PUnit.{v + 1})).inv ≫
        nerveMap (coconeJoinFunctor towerCoconeInPoset.{v})
      = (simplicialJoinBifunctor.map (nerveMap (uliftMonotoneFunctor.{v} hf) ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
          simplicialJoinBifunctor.map (𝟙 (nerve (ULift.{v} ℕ)) ×ₘ
            nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}))) ≫
          (nerveJoinIso (ULift.{v} ℕ) (Discrete PUnit.{v + 1})).inv ≫
          nerveMap (coconeJoinFunctor towerCoconeInPoset.{v}) := by
        rw [Category.assoc]
    _ = simplicialJoinBifunctor.map (𝟙 (nerve (ULift.{v} ℕ)) ×ₘ
          nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1})) ≫
        (simplicialJoinBifunctor.map (nerveMap (uliftMonotoneFunctor.{v} hf) ×ₘ
          𝟙 (nerve (Discrete PUnit.{v + 1}))) ≫
          (nerveJoinIso (ULift.{v} ℕ) (Discrete PUnit.{v + 1})).inv) ≫
        nerveMap (coconeJoinFunctor towerCoconeInPoset.{v}) := by
        rw [h1, Category.assoc, Category.assoc]
    _ = simplicialJoinBifunctor.map (𝟙 (nerve (ULift.{v} ℕ)) ×ₘ
          nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1})) ≫
        (nerveJoinIso (ULift.{v} ℕ) (Discrete PUnit.{v + 1})).inv ≫
        nerveMap (Join.mapPair (uliftMonotoneFunctor.{v} hf) (𝟭 (Discrete PUnit.{v + 1}))) ≫
        nerveMap (coconeJoinFunctor towerCoconeInPoset.{v}) := by
        rw [h2, Category.assoc]
    _ = (simplicialJoinBifunctor.map (𝟙 (nerve (ULift.{v} ℕ)) ×ₘ
          nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1})) ≫
        (nerveJoinIso (ULift.{v} ℕ) (Discrete PUnit.{v + 1})).inv ≫
        nerveMap (coconeJoinFunctor towerCoconeInPoset.{v})) ≫
        nerveMap (coconePosetReindex.{v} hf) := by
        rw [hMapComp, Category.assoc, Category.assoc]

section SpaceDirectImageCocone

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- Object assignment for the strict direct-image cocone functor on `TowerCoconePoset`. -/
@[expose] def directImageCoconeObj (A : ℕ → Set X) (x : TowerCoconePoset.{u + 2}) :
    SmallQuasicategory.{u + 1} :=
  match x with
  | .stage n => ⟨(sheavesOfSpace (A n.down) spaces.{u} : SSet.{u + 1}),
      fullSubcategory_quasicategory _⟩
  | .apex => ⟨(sheavesOfSpace X spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩

/-- Continuous inclusion map associated to `a ≤ b` in `TowerCoconePoset`. -/
@[expose] def directImageCoconeMap (A : ℕ → Set X) (hA : Monotone A)
    {a b : TowerCoconePoset.{u + 2}} (h : a ≤ b) :
    (directImageCoconeObj A a).1 ⟶ (directImageCoconeObj A b).1 :=
  match a, b, h with
  | .stage _, .stage _, hmn =>
    sheafDirectImage ⟨Set.inclusion (hA hmn), continuous_inclusion (hA hmn)⟩ spaces.{u}
  | .stage _, .apex, _ =>
    sheafDirectImage ⟨Subtype.val, continuous_subtype_val⟩ spaces.{u}
  | .apex, .apex, _ => 𝟙 _
  | .apex, .stage _, h => False.elim h

private theorem directImageCoconeMap_id (A : ℕ → Set X) (hA : Monotone A)
    (a : TowerCoconePoset.{u + 2}) :
    directImageCoconeMap A hA (le_refl a) = 𝟙 (directImageCoconeObj A a).1 := by
  cases a with
  | apex => rfl
  | stage n =>
    dsimp only [directImageCoconeMap, directImageCoconeObj]
    have hId : (⟨Set.inclusion (hA (le_refl n.down)), continuous_inclusion (hA (le_refl n.down))⟩ :
        C(A n.down, A n.down)) = ContinuousMap.id _ := by ext x; rfl
    rw [hId, sheafDirectImage_id]

private theorem directImageCoconeMap_comp (A : ℕ → Set X) (hA : Monotone A)
    {a b c : TowerCoconePoset.{u + 2}} (hab : a ≤ b) (hbc : b ≤ c) :
    directImageCoconeMap A hA (hab.trans hbc) =
      directImageCoconeMap A hA hab ≫ directImageCoconeMap A hA hbc := by
  cases a with
  | apex =>
    cases b with
    | apex =>
      cases c with
      | apex => exact (Category.id_comp _).symm
      | stage _ => exact False.elim hbc
    | stage _ => exact False.elim hab
  | stage _ =>
    cases b with
    | apex =>
      cases c with
      | apex => exact (Category.comp_id _).symm
      | stage _ => exact False.elim hbc
    | stage _ =>
      cases c with
      | apex =>
        dsimp only [directImageCoconeMap]
        rw [← sheafDirectImage_comp]
        rfl
      | stage _ =>
        dsimp only [directImageCoconeMap]
        rw [← sheafDirectImage_comp]
        rfl

/-- Strict functor `TowerCoconePoset.{u + 2} ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}`
recording the direct-image cocone `Shv(A_n) ⟶ Shv(X)`. -/
@[expose] def directImageCoconeFunctor (A : ℕ → Set X) (hA : Monotone A) :
    TowerCoconePoset.{u + 2} ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} where
  obj a := directImageCoconeObj A a
  map {a b} h :=
    (eHomEquiv SSet.{u + 2}).symm
      (catInfinity.homPointEquiv (directImageCoconeObj A a) (directImageCoconeObj A b)
        (directImageCoconeMap A hA (leOfHom h)))
  map_id a := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id, directImageCoconeMap_id]
    exact catInfinity.homPointEquiv_id _
  map_comp {a b c} f g := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change catInfinity.homPointEquiv _ _
      (directImageCoconeMap A hA ((leOfHom f).trans (leOfHom g))) = _
    rw [directImageCoconeMap_comp]
    exact catInfinity.homPointEquiv_comp _ _

/-- The strict direct-image cocone in `largeCatInfinity.{u}`. -/
@[expose] def sheafDirectImageTowerCoconeCatInf (A : ℕ → Set X) (hA : Monotone A) :
    simplicialRightCone (nerve (ULift.{u + 2} ℕ)) ⟶ largeCatInfinity.{u} :=
  nerveRightCone towerCoconeInPoset.{u + 2} ≫
    nerveMap (directImageCoconeFunctor A hA) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})

variable [Small.{u} X]

private instance small_subset (S : Set X) : Small.{u} S :=
  small_of_injective (f := Subtype.val) Subtype.val_injective

theorem range_directImageCocone_le_rTop (A : ℕ → Set X) (hA : Monotone A) :
    Subcomplex.range (nerveMap (directImageCoconeFunctor A hA) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})) ≤
      rTop.{u} := by
  rintro ⟨d⟩ _ ⟨σ, rfl⟩
  induction d using SimplexCategory.rec with | _ d
  apply mem_rTop_of_edges
  intro α
  let arr : ComposableArrows TowerCoconePoset.{u + 2} 1 :=
    (nerve TowerCoconePoset.{u + 2}).map α.op σ
  let a := arr.obj 0
  let b := arr.obj 1
  have hab : a ≤ b := leOfHom (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  have hArrEq : arr = ComposableArrows.mk₁ (homOfLE hab) :=
    CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hEdgeVal : (largeCatInfinity.{u}).map α.op
      ((nerveMap (directImageCoconeFunctor A hA) ≫
        ordinaryToSimplicialNerve _).app (Opposite.op ⦋d⦌) σ) =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv (directImageCoconeObj A a)
        (directImageCoconeObj A b)).symm (directImageCoconeMap A hA hab)).val := by
    have hNat := ConcreteCategory.congr_hom
      ((nerveMap (directImageCoconeFunctor A hA) ≫
        ordinaryToSimplicialNerve _).naturality α.op) σ
    refine hNat.symm.trans ?_
    change (nerveMap (directImageCoconeFunctor A hA) ≫
      ordinaryToSimplicialNerve _).app (Opposite.op ⦋1⦌) arr = _
    rw [hArrEq]
    exact ordinaryToSimplicialNerve_catInfinity_edge (directImageCoconeFunctor A hA)
      (homOfLE hab) (directImageCoconeMap A hA hab) rfl
  have hTopos (c : TowerCoconePoset.{u + 2}) :
      IsInfinityTopos.{u, u + 1} (directImageCoconeObj A c).1 := by
    cases c with
    | stage n => exact isInfinityTopos_sheavesOfSpace (A n.down)
    | apex => exact isInfinityTopos_sheavesOfSpace X
  rw [hEdgeVal]
  refine (mem_rTop_edgeEquiv_symm_iff (hTopos a) (hTopos b) (directImageCoconeMap A hA hab)).2 ?_
  have hAdj : ∀ (x y : TowerCoconePoset.{u + 2}) (hxy : x ≤ y),
      ∃ fL : (directImageCoconeObj A y).1 ⟶ (directImageCoconeObj A x).1,
        IsQuasicategoryLeftAdjoint fL (directImageCoconeMap A hA hxy) ∧ IsLeftExact fL := by
    intro x y hxy
    cases x with
    | stage _ =>
      cases y with
      | stage _ =>
        exact ⟨sheafPullback ⟨Set.inclusion (hA hxy), continuous_inclusion (hA hxy)⟩,
          sheafPullback_isLeftAdjoint _, isLeftExact_sheafPullback _⟩
      | apex =>
        exact ⟨sheafPullback ⟨Subtype.val, continuous_subtype_val⟩,
          sheafPullback_isLeftAdjoint _, isLeftExact_sheafPullback _⟩
    | apex =>
      cases y with
      | apex =>
        exact ⟨(identityGeometricMorphism (hTopos .apex)).inverseImage,
          (identityGeometricMorphism (hTopos .apex)).adjunction,
          (identityGeometricMorphism (hTopos .apex)).leftExact⟩
      | stage _ => exact False.elim hxy
  exact hAdj a b hab

/-- **The strict direct-image cocone in `rTop.{u}`** associated to any monotone sequence
`A : ℕ → Set X` of subsets of a small topological space `X`. -/
@[expose] def sheafDirectImageTowerCocone (A : ℕ → Set X) (hA : Monotone A) :
    simplicialRightCone (nerve (ULift.{u + 2} ℕ)) ⟶ rTop.{u} :=
  nerveRightCone towerCoconeInPoset.{u + 2} ≫
    Subcomplex.lift (nerveMap (directImageCoconeFunctor A hA) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
      (range_directImageCocone_le_rTop A hA)

theorem sheafDirectImageTowerCocone_ι (A : ℕ → Set X) (hA : Monotone A) :
    sheafDirectImageTowerCocone A hA ≫ rTop.{u}.ι = sheafDirectImageTowerCoconeCatInf A hA := by
  rw [sheafDirectImageTowerCocone, Category.assoc, Subcomplex.lift_ι,
    sheafDirectImageTowerCoconeCatInf]

private theorem sheafDirectImageTowerCocone_reindex {A B : ℕ → Set X}
    (hA : Monotone A) (hB : Monotone B) {f : ℕ → ℕ} (hf : Monotone f)
    (hEq : ∀ n, B (f n) = A n) :
    simplicialJoinBifunctor.map (nerveMap (uliftMonotoneFunctor.{u + 2} hf) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        sheafDirectImageTowerCocone B hB =
      sheafDirectImageTowerCocone A hA := by
  have hFun : coconePosetReindex.{u + 2} hf ⋙ directImageCoconeFunctor B hB =
      directImageCoconeFunctor A hA := by
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y g ↦ ?_)
    · cases x with
      | apex => rfl
      | stage n =>
        change directImageCoconeObj B (.stage (ULift.up (f n.down))) =
          directImageCoconeObj A (.stage n)
        exact Subtype.ext (congrArg (fun S : Set X ↦ (sheavesOfSpace S spaces.{u} : SSet.{u + 1}))
          (hEq n.down))
    · cases x with
      | apex =>
        cases y with
        | apex =>
          have hg : g = 𝟙 _ := Subsingleton.elim _ _
          rw [hg, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, eqToHom_refl]
          change (𝟙 ((directImageCoconeFunctor A hA).obj .apex)) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
          rw [Category.id_comp, Category.id_comp]
        | stage _ => exact False.elim (leOfHom g)
      | stage m =>
        cases y with
        | apex =>
          let F_obj (S : Set X) : ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
            ⟨(sheavesOfSpace S spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
          have hCastX : ∀ (S T : Set X) (hST : S = T),
              ((eHomEquiv SSet.{u + 2}).symm
                (catInfinity.homPointEquiv (F_obj S)
                  (⟨(sheavesOfSpace X spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩ :
                    ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
                  (sheafDirectImage ⟨Subtype.val, continuous_subtype_val⟩ spaces.{u})) :
                  F_obj S ⟶ _) =
                eqToHom (by rw [hST]) ≫
                  ((eHomEquiv SSet.{u + 2}).symm
                    (catInfinity.homPointEquiv (F_obj T)
                      (⟨(sheavesOfSpace X spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩ :
                        ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
                      (sheafDirectImage ⟨Subtype.val, continuous_subtype_val⟩ spaces.{u})) :
                      F_obj T ⟶ _) ≫
                  eqToHom rfl := by
            intro S T hST; subst hST; simp
          exact hCastX (B (f m.down)) (A m.down) (hEq m.down)
        | stage n =>
          have hmn : (TowerCoconePoset.stage m) ≤ (TowerCoconePoset.stage n) := leOfHom g
          let F_obj (S : Set X) : ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
            ⟨(sheavesOfSpace S spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
          have hCast : ∀ (S₁ S₂ T₁ T₂ : Set X) (h1 : S₁ = T₁) (h2 : S₂ = T₂)
              (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂),
              ((eHomEquiv SSet.{u + 2}).symm
                (catInfinity.homPointEquiv (F_obj S₁) (F_obj S₂)
                  (sheafDirectImage ⟨Set.inclusion hS, continuous_inclusion hS⟩ spaces.{u})) :
                  F_obj S₁ ⟶ F_obj S₂) =
                eqToHom (by rw [h1]) ≫
                  ((eHomEquiv SSet.{u + 2}).symm
                    (catInfinity.homPointEquiv (F_obj T₁) (F_obj T₂)
                      (sheafDirectImage ⟨Set.inclusion hT, continuous_inclusion hT⟩ spaces.{u})) :
                      F_obj T₁ ⟶ F_obj T₂) ≫
                  eqToHom (by rw [h2]) := by
            intro S₁ S₂ T₁ T₂ h1 h2 hS hT; subst h1; subst h2; simp
          exact hCast (B (f m.down)) (B (f n.down)) (A m.down) (A n.down) (hEq m.down) (hEq n.down)
            (hB (hf hmn)) (hA hmn)
  have hNerve : nerveMap (coconePosetReindex.{u + 2} hf) ≫
        nerveMap (directImageCoconeFunctor B hB) =
      nerveMap (directImageCoconeFunctor A hA) := by
    rw [nerveMap_comp_eq, hFun]
  apply (cancel_mono rTop.{u}.ι).1
  rw [Category.assoc, sheafDirectImageTowerCocone_ι, sheafDirectImageTowerCocone_ι,
    sheafDirectImageTowerCoconeCatInf, sheafDirectImageTowerCoconeCatInf]
  calc
    simplicialJoinBifunctor.map (nerveMap (uliftMonotoneFunctor.{u + 2} hf) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        nerveRightCone towerCoconeInPoset.{u + 2} ≫
        nerveMap (directImageCoconeFunctor B hB) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
      = (simplicialJoinBifunctor.map (nerveMap (uliftMonotoneFunctor.{u + 2} hf) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
          nerveRightCone towerCoconeInPoset.{u + 2}) ≫
          nerveMap (directImageCoconeFunctor B hB) ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
        rw [Category.assoc]
    _ = nerveRightCone towerCoconeInPoset.{u + 2} ≫
        (nerveMap (coconePosetReindex.{u + 2} hf) ≫ nerveMap (directImageCoconeFunctor B hB)) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
        rw [nerveRightCone_reindex hf, Category.assoc, Category.assoc]
    _ = nerveRightCone towerCoconeInPoset.{u + 2} ≫
        nerveMap (directImageCoconeFunctor A hA) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
        rw [hNerve]

/-- **Cofinal interleaving in `rTop.{u}` for open-interior exhaustions.**
If `∀ n, A n ⊆ interior (A (n + 1))`, then the strict direct-image cocone
`Shv(A_•) → Shv(X)` is a colimit diagram in `rTop.{u}` if and only if the open direct-image
cocone `Shv(interior (A_•)) → Shv(X)` is a colimit diagram in `rTop.{u}`. -/
theorem isColimitDiagram_sheafDirectImageTowerCocone_iff_interior {A : ℕ → Set X}
    (hA : Monotone A) (hInt : ∀ n, A n ⊆ interior (A (n + 1))) :
    IsColimitDiagram (sheafDirectImageTowerCocone A hA) ↔
      IsColimitDiagram (sheafDirectImageTowerCocone (fun n ↦ interior (A n))
        (fun _ _ h ↦ interior_mono (hA h))) := by
  let hInter := monotone_interleavedExhaustion hInt
  let cInter := sheafDirectImageTowerCocone (interleavedExhaustion A) hInter
  have hOdd : IsColimitDiagram cInter ↔ IsColimitDiagram (sheafDirectImageTowerCocone A hA) := by
    rw [← sheafDirectImageTowerCocone_reindex hA hInter
      (f := fun n ↦ 2 * n + 1) (fun _ _ h ↦ Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1)
      (interleavedExhaustion_odd A)]
    exact isColimitDiagram_restrict_iff isCofinal_nerveMap_oddNatFunctor cInter
  have hEven : IsColimitDiagram cInter ↔
      IsColimitDiagram (sheafDirectImageTowerCocone (fun n ↦ interior (A n))
        (fun _ _ h ↦ interior_mono (hA h))) := by
    rw [← sheafDirectImageTowerCocone_reindex (fun _ _ h ↦ interior_mono (hA h)) hInter
      (f := fun n ↦ 2 * n) (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
      (interleavedExhaustion_even A)]
    exact isColimitDiagram_restrict_iff isCofinal_nerveMap_evenNatFunctor cInter
  exact hOdd.symm.trans hEven

/-- **Cofinal interleaving in `largeCatInfinity.{u}` for open-interior exhaustions.** -/
theorem isColimitDiagram_sheafDirectImageTowerCoconeCatInf_iff_interior {A : ℕ → Set X}
    (hA : Monotone A) (hInt : ∀ n, A n ⊆ interior (A (n + 1))) :
    IsColimitDiagram (sheafDirectImageTowerCoconeCatInf A hA) ↔
      IsColimitDiagram (sheafDirectImageTowerCoconeCatInf (fun n ↦ interior (A n))
        (fun _ _ h ↦ interior_mono (hA h))) := by
  let hInter := monotone_interleavedExhaustion hInt
  let cInter := sheafDirectImageTowerCoconeCatInf (interleavedExhaustion A) hInter
  have hOddEq : simplicialJoinBifunctor.map (nerveMap oddNatFunctor.{u + 2} ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        cInter = sheafDirectImageTowerCoconeCatInf A hA := by
    have hR := congrArg (· ≫ rTop.{u}.ι) (sheafDirectImageTowerCocone_reindex hA hInter
      (f := fun n ↦ 2 * n + 1) (fun _ _ h ↦ Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1)
      (interleavedExhaustion_odd A))
    simpa only [cInter, oddNatFunctor, Category.assoc, sheafDirectImageTowerCocone_ι] using hR
  have hEvenEq : simplicialJoinBifunctor.map (nerveMap evenNatFunctor.{u + 2} ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        cInter = sheafDirectImageTowerCoconeCatInf (fun n ↦ interior (A n))
          (fun _ _ h ↦ interior_mono (hA h)) := by
    have hR := congrArg (· ≫ rTop.{u}.ι) (sheafDirectImageTowerCocone_reindex
      (fun _ _ h ↦ interior_mono (hA h)) hInter (f := fun n ↦ 2 * n)
      (fun _ _ h ↦ Nat.mul_le_mul_left 2 h) (interleavedExhaustion_even A))
    simpa only [cInter, evenNatFunctor, Category.assoc, sheafDirectImageTowerCocone_ι] using hR
  have hOdd : IsColimitDiagram cInter ↔ IsColimitDiagram (sheafDirectImageTowerCoconeCatInf A hA) := by
    rw [← hOddEq]; exact isColimitDiagram_restrict_iff isCofinal_nerveMap_oddNatFunctor cInter
  have hEven : IsColimitDiagram cInter ↔
      IsColimitDiagram (sheafDirectImageTowerCoconeCatInf (fun n ↦ interior (A n))
        (fun _ _ h ↦ interior_mono (hA h))) := by
    rw [← hEvenEq]; exact isColimitDiagram_restrict_iff isCofinal_nerveMap_evenNatFunctor cInter
  exact hOdd.symm.trans hEven

end SpaceDirectImageCocone

end RTopInterleaving

/-! ### Section 3: Interleaved `TowerConePoset` subcomplex and Joyal extension -/

section InterleavedConeExtension

/-- `nerveLeftCone towerConeInPoset.{v}` is an isomorphism of simplicial sets
`simplicialLeftCone (nerve NatTower.{v}) ≅ nerve TowerConePoset.{v}`. -/
theorem isIso_nerveLeftCone_towerConeInPoset :
    IsIso (nerveLeftCone towerConeInPoset.{v}) := by
  unfold nerveLeftCone joinConeMap
  have hPt : IsIso (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1})) := by
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ d
    rw [isIso_iff_bijective]
    refine ⟨fun x y _ ↦ stdSimplex.ext _ _ fun i ↦ Fin.eq_zero (x i) |>.trans (Fin.eq_zero (y i)).symm,
      fun y ↦ ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0), ?_⟩⟩
    refine CategoryTheory.Functor.ext (fun _ ↦ by cases y.obj _; rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hJoin : IsIso (simplicialJoinBifunctor.map
      (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}) ×ₘ 𝟙 (nerve NatTower.{v}))) := by
    have hPair : IsIso (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}) ×ₘ 𝟙 (nerve NatTower.{v})) :=
      ⟨⟨inv (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1})) ×ₘ 𝟙 (nerve NatTower.{v}),
        Prod.ext (IsIso.hom_inv_id _) (Category.id_comp _),
        Prod.ext (IsIso.inv_hom_id _) (Category.id_comp _)⟩⟩
    exact Functor.map_isIso simplicialJoinBifunctor _
  let invF : TowerConePoset.{v} ⥤ Join (Discrete PUnit.{v + 1}) NatTower.{v} :=
    { obj x := match x with
        | .apex => Join.left ⟨PUnit.unit⟩
        | .stage n => Join.right (Opposite.op n)
      map {x y} h := match x, y, h with
        | .apex, .apex, _ => 𝟙 _
        | .apex, .stage n, _ => Join.edge (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}) (Opposite.op n)
        | .stage m, .stage n, h =>
          have hmn : (TowerConePoset.stage m) ≤ (TowerConePoset.stage n) := leOfHom h
          (Join.inclRight (Discrete PUnit.{v + 1}) NatTower.{v}).map
            (homOfLE (X := ULift.{v} ℕ) (ULift.up_le.2 hmn)).op
        | .stage _, .apex, h => False.elim (leOfHom h)
      map_id x := by cases x <;> rfl
      map_comp {x y z} f g := by
        cases x with
        | apex =>
          cases y with
          | apex => cases z <;> rfl
          | stage _ =>
            cases z with
            | apex => exact False.elim (leOfHom g)
            | stage _ => rfl
        | stage _ =>
          cases y with
          | apex => exact False.elim (leOfHom f)
          | stage _ =>
            cases z with
            | apex => exact False.elim (leOfHom g)
            | stage _ => rfl }
  have hCatIso : IsIso (nerveMap (coneFunctor towerConeInPoset.{v})) := by
    refine ⟨⟨nerveMap invF, ?_, ?_⟩⟩
    · rw [nerveMap_comp_eq]
      have hL : coneFunctor towerConeInPoset.{v} ⋙ invF = 𝟭 _ := by
        refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
        · cases x with
          | left a => cases a; rfl
          | right _ => rfl
        · cases x with
          | left a =>
            cases a with | mk a =>
            cases a; cases y with
            | left b =>
              cases b with | mk b =>
              cases b
              rw [eqToHom_refl]
              change (coneFunctor towerConeInPoset.{v} ⋙ invF).map f =
                𝟙 (Join.left (Discrete.mk PUnit.unit)) ≫ f ≫
                  𝟙 (Join.left (Discrete.mk PUnit.unit))
              rw [Category.id_comp, Category.comp_id]
              exact ULift.ext (Subsingleton.elim _ _)
            | right _ => rfl
          | right a =>
            cases y with
            | left _ => exact PEmpty.elim f
            | right b =>
              rw [eqToHom_refl]
              change (coneFunctor towerConeInPoset.{v} ⋙ invF).map f =
                𝟙 (Join.right a) ≫ f ≫ 𝟙 (Join.right b)
              rw [Category.id_comp, Category.comp_id]
              exact ULift.ext (Subsingleton.elim _ _)
      rw [hL, nerveMap_id_eq]
    · rw [nerveMap_comp_eq]
      have hR : invF ⋙ coneFunctor towerConeInPoset.{v} = 𝟭 _ := by
        refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) fun x y f ↦ ?_
        cases x with
        | apex =>
          cases y with
          | apex => exact Subsingleton.elim _ _
          | stage _ => exact Subsingleton.elim _ _
        | stage _ =>
          cases y with
          | apex => exact False.elim (leOfHom f)
          | stage _ => exact Subsingleton.elim _ _
      rw [hR, nerveMap_id_eq]
  infer_instance

/-- The canonical isomorphism `simplicialLeftCone (nerve NatTower.{v}) ≅ nerve TowerConePoset.{v}`. -/
@[expose] def towerConePosetIso :
    simplicialLeftCone (nerve NatTower.{v}) ≅ nerve TowerConePoset.{v} :=
  have := isIso_nerveLeftCone_towerConeInPoset.{v}
  asIso (nerveLeftCone towerConeInPoset.{v})

/-- Reindex `TowerConePoset.{v}` along a monotone function `f : ℕ → ℕ`. -/
@[expose] def conePosetReindex {f : ℕ → ℕ} (hf : Monotone f) :
    TowerConePoset.{v} ⥤ TowerConePoset.{v} where
  obj x := match x with
    | .apex => .apex
    | .stage n => .stage (ULift.up (f n.down))
  map {x y} h := match x, y, h with
    | .apex, _, _ => homOfLE (X := TowerConePoset.{v}) trivial
    | .stage m, .stage n, h =>
      have hmn : (TowerConePoset.stage m) ≤ (TowerConePoset.stage n) := leOfHom h
      homOfLE (X := TowerConePoset.{v}) (hf hmn)
    | .stage _, .apex, h => False.elim (leOfHom h)

/-- Even cone reindexing `apex ↦ apex`, `stage n ↦ stage (2 * n)`. -/
@[expose] def evenConeFunctor : TowerConePoset.{v} ⥤ TowerConePoset.{v} :=
  conePosetReindex.{v} (f := fun n ↦ 2 * n) fun _ _ h ↦ Nat.mul_le_mul_left 2 h

/-- Odd cone reindexing `apex ↦ apex`, `stage n ↦ stage (2 * n + 1)`. -/
@[expose] def oddConeFunctor : TowerConePoset.{v} ⥤ TowerConePoset.{v} :=
  conePosetReindex.{v} (f := fun n ↦ 2 * n + 1) fun _ _ h ↦
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1

private theorem nerveLeftCone_reindex {f : ℕ → ℕ} (hf : Monotone f) :
    simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{v}) ×ₘ nerveMap (uliftMonotoneFunctor.{v} hf).op) ≫
        nerveLeftCone towerConeInPoset.{v} =
      nerveLeftCone towerConeInPoset.{v} ≫ nerveMap (conePosetReindex.{v} hf) := by
  unfold nerveLeftCone joinConeMap
  have h1 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ
        nerveMap (uliftMonotoneFunctor.{v} hf).op) ≫
      simplicialJoinBifunctor.map (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}) ×ₘ
        𝟙 (nerve NatTower.{v})) =
      simplicialJoinBifunctor.map (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}) ×ₘ
        𝟙 (nerve NatTower.{v})) ≫
      simplicialJoinBifunctor.map (𝟙 (nerve (Discrete PUnit.{v + 1})) ×ₘ
        nerveMap (uliftMonotoneFunctor.{v} hf).op) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have h2 : simplicialJoinBifunctor.map (𝟙 (nerve (Discrete PUnit.{v + 1})) ×ₘ
        nerveMap (uliftMonotoneFunctor.{v} hf).op) ≫
      (nerveJoinIso (Discrete PUnit.{v + 1}) NatTower.{v}).inv =
      (nerveJoinIso (Discrete PUnit.{v + 1}) NatTower.{v}).inv ≫
      nerveMap (Join.mapPair (𝟭 (Discrete PUnit.{v + 1})) (uliftMonotoneFunctor.{v} hf).op) := by
    have hNat := nerveJoinIso_naturality (𝟭 (Discrete PUnit.{v + 1})) (uliftMonotoneFunctor.{v} hf).op
    rw [nerveMap_id_eq] at hNat
    rw [Iso.comp_inv_eq, Category.assoc, hNat, Iso.inv_hom_id_assoc]
    rfl
  have h3 : Join.mapPair (𝟭 (Discrete PUnit.{v + 1})) (uliftMonotoneFunctor.{v} hf).op ⋙
        coneFunctor towerConeInPoset.{v} =
      coneFunctor towerConeInPoset.{v} ⋙ conePosetReindex.{v} hf := by
    refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) fun x y g ↦ ?_
    cases x with
    | left _ =>
      cases y with
      | left _ => exact Subsingleton.elim _ _
      | right _ => exact Subsingleton.elim _ _
    | right _ =>
      cases y with
      | left _ => exact PEmpty.elim g
      | right _ => exact Subsingleton.elim _ _
  have hMapComp : nerveMap (Join.mapPair (𝟭 (Discrete PUnit.{v + 1})) (uliftMonotoneFunctor.{v} hf).op) ≫
        nerveMap (coneFunctor towerConeInPoset.{v}) =
      nerveMap (coneFunctor towerConeInPoset.{v}) ≫ nerveMap (conePosetReindex.{v} hf) := by
    rw [nerveMap_comp_eq, nerveMap_comp_eq, h3]
  calc
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ nerveMap (uliftMonotoneFunctor.{v} hf).op) ≫
        simplicialJoinBifunctor.map (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}) ×ₘ
          𝟙 (nerve NatTower.{v})) ≫
        (nerveJoinIso (Discrete PUnit.{v + 1}) NatTower.{v}).inv ≫
        nerveMap (coneFunctor towerConeInPoset.{v})
      = (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ
            nerveMap (uliftMonotoneFunctor.{v} hf).op) ≫
          simplicialJoinBifunctor.map (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}) ×ₘ
            𝟙 (nerve NatTower.{v}))) ≫
          (nerveJoinIso (Discrete PUnit.{v + 1}) NatTower.{v}).inv ≫
          nerveMap (coneFunctor towerConeInPoset.{v}) := by
        rw [Category.assoc]
    _ = simplicialJoinBifunctor.map (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}) ×ₘ
          𝟙 (nerve NatTower.{v})) ≫
        (simplicialJoinBifunctor.map (𝟙 (nerve (Discrete PUnit.{v + 1})) ×ₘ
          nerveMap (uliftMonotoneFunctor.{v} hf).op) ≫
          (nerveJoinIso (Discrete PUnit.{v + 1}) NatTower.{v}).inv) ≫
        nerveMap (coneFunctor towerConeInPoset.{v}) := by
        rw [h1, Category.assoc, Category.assoc]
    _ = simplicialJoinBifunctor.map (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}) ×ₘ
          𝟙 (nerve NatTower.{v})) ≫
        (nerveJoinIso (Discrete PUnit.{v + 1}) NatTower.{v}).inv ≫
        nerveMap (Join.mapPair (𝟭 (Discrete PUnit.{v + 1})) (uliftMonotoneFunctor.{v} hf).op) ≫
        nerveMap (coneFunctor towerConeInPoset.{v}) := by
        rw [h2, Category.assoc]
    _ = (simplicialJoinBifunctor.map (nervePoint (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}) ×ₘ
          𝟙 (nerve NatTower.{v})) ≫
        (nerveJoinIso (Discrete PUnit.{v + 1}) NatTower.{v}).inv ≫
        nerveMap (coneFunctor towerConeInPoset.{v})) ≫
        nerveMap (conePosetReindex.{v} hf) := by
        rw [hMapComp, Category.assoc, Category.assoc]

/-- The 3-simplex `cellSimplex n : Δ[3] ⟶ nerve TowerConePoset.{v}` on vertices
`(.apex, .stage (2n + 2), .stage (2n + 1), .stage (2n))`. -/
@[expose] def cellSimplex (n : ℕ) : (Δ[3] : SSet.{v}) ⟶ nerve TowerConePoset.{v} :=
  let v : Fin 4 → TowerConePoset.{v} := fun i ↦ match i with
    | 0 => .apex
    | 1 => .stage (ULift.up (2 * n + 2))
    | 2 => .stage (ULift.up (2 * n + 1))
    | 3 => .stage (ULift.up (2 * n))
  have hv : Monotone v := by
    have hSt (a b : ℕ) (h : b ≤ a) :
        (TowerConePoset.stage (ULift.up.{v} a)) ≤ .stage (ULift.up.{v} b) := h
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [v]
    all_goals try trivial
    all_goals exact hSt _ _ (by omega)
  (stdSimplex.isoNerve 3).hom ≫ nerveMap
    { obj x := v x.down
      map h := homOfLE (X := TowerConePoset.{v}) (hv (ULift.up_le.1 (leOfHom h))) }

private theorem cellSimplex_obj (n : ℕ) {d : ℕ} (s : (Δ[3] : SSet.{v}) _⦋d⦌) (k : Fin (d + 1)) :
    ((cellSimplex.{v} n).app (Opposite.op ⦋d⦌) s).obj k =
      match s k with
      | 0 => .apex
      | 1 => .stage (ULift.up (2 * n + 2))
      | 2 => .stage (ULift.up (2 * n + 1))
      | 3 => .stage (ULift.up (2 * n)) :=
  rfl

private instance mono_cellSimplex (n : ℕ) : Mono (cellSimplex.{v} n) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with | _ d
  rw [mono_iff_injective]
  intro s t h
  apply stdSimplex.ext
  intro k
  have hk := congrArg (fun x : ComposableArrows TowerConePoset.{v} d ↦ x.obj k) h
  rw [cellSimplex_obj, cellSimplex_obj] at hk
  generalize hs : s k = a at hk
  generalize ht : t k = b at hk
  fin_cases a <;> fin_cases b
  all_goals first | rfl | (simp at hk)

/-- Subcomplex of `nerve TowerConePoset.{v}` spanned by chains whose stages are all even. -/
private def evenConeSub : (nerve TowerConePoset.{v}).Subcomplex where
  obj d := { x | ∀ k : Fin (d.unop.len + 1), match x.obj k with
    | .apex => True
    | .stage m => m.down % 2 = 0 }
  map f _x hx k := hx (f.unop.toOrderHom k)

/-- Subcomplex of `nerve TowerConePoset.{v}` spanned by the `n`-th interleaved 3-cell
`(.apex, .stage (2n + 2), .stage (2n + 1), .stage (2n))`. -/
private def cellSub (n : ℕ) : (nerve TowerConePoset.{v}).Subcomplex :=
  Subcomplex.range (cellSimplex.{v} n)

private theorem mem_cellSub_iff (n : ℕ) {d : ℕ} (x : (nerve TowerConePoset.{v}) _⦋d⦌) :
    x ∈ (cellSub.{v} n).obj (Opposite.op ⦋d⦌) ↔
      ∀ k : Fin (d + 1), match x.obj k with
        | .apex => True
        | .stage m => 2 * n ≤ m.down ∧ m.down ≤ 2 * n + 2 := by
  constructor
  · rintro ⟨s, rfl⟩ k
    rw [cellSimplex_obj]
    generalize s k = j
    fin_cases j <;> simp
  · intro hx
    let sFun : Fin (d + 1) → Fin 4 := fun k ↦ match x.obj k with
      | .apex => 0
      | .stage m =>
        if m.down = 2 * n + 2 then 1
        else if m.down = 2 * n + 1 then 2
        else 3
    have hsMono : Monotone sFun := by
      intro i j hij
      have hle := leOfHom (x.map (homOfLE hij))
      have hi := hx i
      have hj := hx j
      dsimp only [sFun]
      cases hxi : x.obj i with
      | apex => simp
      | stage mi =>
        cases hxj : x.obj j with
        | apex => rw [hxi, hxj] at hle; exact False.elim hle
        | stage mj =>
          rw [hxi, hxj] at hle
          rw [hxi] at hi; rw [hxj] at hj
          change mj.down ≤ mi.down at hle
          dsimp only at hi hj ⊢
          split_ifs <;> omega
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨sFun, hsMono⟩), ?_⟩
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [cellSimplex_obj]
    have hk := hx k
    change (match sFun k with
      | 0 => TowerConePoset.apex
      | 1 => .stage (ULift.up (2 * n + 2))
      | 2 => .stage (ULift.up (2 * n + 1))
      | 3 => .stage (ULift.up (2 * n))) = _
    dsimp only [sFun]
    cases hxk : x.obj k with
    | apex => rfl
    | stage m =>
      rw [hxk] at hk
      dsimp only at hk ⊢
      split_ifs with h1 h2
      · exact congrArg TowerConePoset.stage (ULift.ext h1.symm)
      · exact congrArg TowerConePoset.stage (ULift.ext h2.symm)
      · apply congrArg TowerConePoset.stage; apply ULift.ext
        change 2 * n = m.down; omega

/-- Subcomplex of `nerve TowerConePoset.{v}` spanned by chains whose stages differ by at most `1`. -/
private def spineConeSub : (nerve TowerConePoset.{v}).Subcomplex where
  obj d := { x | ∀ i j : Fin (d.unop.len + 1), match x.obj i, x.obj j with
    | .stage mi, .stage mj => mi.down ≤ mj.down + 1
    | _, _ => True }
  map f _x hx i j := hx (f.unop.toOrderHom i) (f.unop.toOrderHom j)

/-- Subcomplex of `evenConeSub` spanned by even chains whose stages differ by at most `2`. -/
private def evenSpineConeSub : (nerve TowerConePoset.{v}).Subcomplex where
  obj d := { x | x ∈ evenConeSub.obj d ∧
    ∀ i j : Fin (d.unop.len + 1), match x.obj i, x.obj j with
      | .stage mi, .stage mj => mi.down ≤ mj.down + 2
      | _, _ => True }
  map f _x hx := ⟨evenConeSub.map f hx.1, fun i j ↦ hx.2 (f.unop.toOrderHom i) (f.unop.toOrderHom j)⟩

/-- Intermediate subcomplex `spineConeSub ⊔ ⨆ n, cellSub n`. -/
private def midConeSub : (nerve TowerConePoset.{v}).Subcomplex :=
  spineConeSub.{v} ⊔ ⨆ n : ℕ, cellSub.{v} n

/-- The glued interleaved subcomplex `evenConeSub ⊔ ⨆ n, cellSub n`. -/
private def interleavedConeSub : (nerve TowerConePoset.{v}).Subcomplex :=
  evenConeSub.{v} ⊔ ⨆ n : ℕ, cellSub.{v} n

private theorem spineConeSub_le_interleavedConeSub :
    spineConeSub.{v} ≤ interleavedConeSub.{v} := by
  rintro ⟨d⟩ x hx
  induction d using SimplexCategory.rec with | _ d
  by_cases hEven : x ∈ evenConeSub.obj (Opposite.op ⦋d⦌)
  · exact Or.inl hEven
  · right
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    have hExists : ∃ k : Fin (d + 1), ∃ m : ULift.{v} ℕ,
        x.obj k = .stage m ∧ m.down % 2 = 1 := by
      by_contra hAll
      apply hEven
      intro k
      cases hxk : x.obj k with
      | apex => trivial
      | stage m =>
        by_contra hne
        exact hAll ⟨k, m, hxk, by omega⟩
    obtain ⟨k₀, m₀, hk₀, hodd⟩ := hExists
    refine ⟨m₀.down / 2, (mem_cellSub_iff _ x).2 fun k ↦ ?_⟩
    cases hxk : x.obj k with
    | apex => trivial
    | stage m =>
      have h1 := hx k k₀
      have h2 := hx k₀ k
      rw [hxk, hk₀] at h1 h2
      omega

private theorem midConeSub_le_interleavedConeSub :
    midConeSub.{v} ≤ interleavedConeSub.{v} :=
  sup_le spineConeSub_le_interleavedConeSub le_sup_right

private theorem midConeSub_sup_evenConeSub :
    midConeSub.{v} ⊔ evenConeSub.{v} = interleavedConeSub.{v} := by
  refine le_antisymm (sup_le midConeSub_le_interleavedConeSub le_sup_left)
    (sup_le le_sup_right (le_sup_right.trans le_sup_left))

private theorem midConeSub_inf_evenConeSub :
    midConeSub.{v} ⊓ evenConeSub.{v} = evenSpineConeSub.{v} := by
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ d
  constructor
  · rintro ⟨hMid, hEven⟩
    refine ⟨hEven, fun i j ↦ ?_⟩
    rcases hMid with hSp | hCell
    · have hij := hSp i j
      cases hxi : x.obj i <;> cases hxj : x.obj j <;> try trivial
      rw [hxi, hxj] at hij; omega
    · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hCell
      obtain ⟨n, hn⟩ := hCell
      have hi := (mem_cellSub_iff n x).1 hn i
      have hj := (mem_cellSub_iff n x).1 hn j
      cases hxi : x.obj i <;> cases hxj : x.obj j <;> try trivial
      rw [hxi] at hi; rw [hxj] at hj; omega
  · rintro ⟨hEven, hDiff⟩
    refine ⟨?_, hEven⟩
    by_cases hStage : ∃ k : Fin (d + 1), ∃ m : ULift.{v} ℕ, x.obj k = .stage m
    · right
      rw [Subfunctor.iSup_obj, Set.mem_iUnion]
      -- Find the minimum stage value (which is at `Fin.last d`!).
      obtain ⟨k₀, m₀, hk₀⟩ := hStage
      have hLast : ∃ m₁ : ULift.{v} ℕ, x.obj (Fin.last d) = .stage m₁ := by
        have hle := leOfHom (x.map (homOfLE (Fin.le_last k₀)))
        rw [hk₀] at hle
        cases hxL : x.obj (Fin.last d) with
        | apex => rw [hxL] at hle; exact False.elim hle
        | stage m₁ => exact ⟨m₁, rfl⟩
      obtain ⟨m₁, hm₁⟩ := hLast
      have hm₁Even : m₁.down % 2 = 0 := by have := hEven (Fin.last d); rw [hm₁] at this; exact this
      refine ⟨m₁.down / 2, (mem_cellSub_iff _ x).2 fun k ↦ ?_⟩
      cases hxk : x.obj k with
      | apex => trivial
      | stage m =>
        have hle := leOfHom (x.map (homOfLE (Fin.le_last k)))
        rw [hxk, hm₁] at hle
        change m₁.down ≤ m.down at hle
        have hd := hDiff k (Fin.last d)
        rw [hxk, hm₁] at hd
        omega
    · left
      intro i j
      cases hxi : x.obj i with
      | apex => trivial
      | stage mi => exact (hStage ⟨i, mi, hxi⟩).elim

private theorem cellSub_inf_cellSub_le_spine {n m : ℕ} (hnm : n ≠ m) :
    cellSub.{v} n ⊓ cellSub.{v} m ≤ spineConeSub.{v} := by
  rintro ⟨d⟩ x ⟨hn, hm⟩ i j
  induction d using SimplexCategory.rec with | _ d
  have hi₁ := (mem_cellSub_iff n x).1 hn i
  have hi₂ := (mem_cellSub_iff m x).1 hm i
  have hj₁ := (mem_cellSub_iff n x).1 hn j
  have hj₂ := (mem_cellSub_iff m x).1 hm j
  cases hxi : x.obj i <;> cases hxj : x.obj j <;> try trivial
  rw [hxi] at hi₁ hi₂; rw [hxj] at hj₁ hj₂
  omega

/-- The subcomplex `d₁ ∪ d₃ ⊆ Δ[3]` (faces `{0, 2, 3}` and `{0, 1, 2}`). -/
private def cellSpineFace : (Δ[3] : SSet.{v}).Subcomplex :=
  stdSimplex.face (n := 3) {1}ᶜ ⊔ stdSimplex.face (n := 3) {3}ᶜ

private theorem cellSpineFace_eq_preimage (n : ℕ) :
    cellSpineFace.{v} = (spineConeSub.{v}).preimage (cellSimplex.{v} n) := by
  ext ⟨d⟩ s
  induction d using SimplexCategory.rec with | _ d
  simp only [cellSpineFace, Subfunctor.max_obj, Set.mem_union, stdSimplex.mem_face_iff,
    Finset.mem_compl, Finset.mem_singleton, Subcomplex.preimage_obj, Set.mem_preimage]
  constructor
  · rintro (h1 | h3) i j
    · rw [cellSimplex_obj, cellSimplex_obj]
      have hi := h1 i; have hj := h1 j
      generalize s i = a at hi; generalize s j = b at hj
      fin_cases a <;> fin_cases b <;> dsimp only at *
      all_goals try trivial
      all_goals omega
    · rw [cellSimplex_obj, cellSimplex_obj]
      have hi := h3 i; have hj := h3 j
      generalize s i = a at hi; generalize s j = b at hj
      fin_cases a <;> fin_cases b <;> dsimp only at *
      all_goals try trivial
      all_goals omega
  · intro h
    by_cases hHas1 : ∃ i, s i = 1
    · right
      intro j hj3
      obtain ⟨i, hi1⟩ := hHas1
      have hij := h i j
      rw [cellSimplex_obj, cellSimplex_obj, hi1, hj3] at hij
      dsimp only at hij
      omega
    · left
      intro i hi1
      exact hHas1 ⟨i, hi1⟩

private theorem innerFibration_of_categoricalFibrations
    {X Y : SSet.{v}} {p : X ⟶ Y} (hp : SSet.categoricalFibrations p) :
    InnerFibration p := by
  let : ModelCategory SSet.{v} := joyalModelCategory.{v}
  have hFib : Fibration p := (fibration_iff p).2 (joyalModelCategory_classes.{v}.2.2 ▸ hp)
  refine ⟨fun _ _ j hj ↦ ?_⟩
  have hjAnod : SSet.innerAnodyneExtensions j :=
    MorphismProperty.le_llp_rlp SSet.innerHornInclusions.{v} j hj
  have hTriv : trivialCofibrations SSet.{v} j := by
    rw [trivialCofibrations, joyalModelCategory_classes.{v}.1, joyalModelCategory_classes.{v}.2.1]
    exact ⟨innerHornInclusions_le_monomorphisms j hj, hjAnod.categoricalEquivalence⟩
  have hMem : (trivialCofibrations SSet.{v}).rlp p := by
    rw [trivialCofibrations_rlp]; exact mem_fibrations p
  exact hMem j hTriv

private theorem horn21_comp_δ0_le_cellSpineFace :
    Subcomplex.range (Λ[2, 1].ι ≫ stdSimplex.δ (0 : Fin 4)) ≤ cellSpineFace.{v} := by
  rintro ⟨d⟩ _ ⟨⟨s, hs⟩, rfl⟩
  induction d using SimplexCategory.rec with | _ d
  rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hs
  obtain ⟨⟨j, hjne⟩, hj⟩ := hs
  rw [stdSimplex.mem_face_iff] at hj
  change ((stdSimplex.δ (0 : Fin 4)).app (Opposite.op ⦋d⦌) s) ∈
    (stdSimplex.face (n := 3) {1}ᶜ ⊔ stdSimplex.face (n := 3) {3}ᶜ).obj (Opposite.op ⦋d⦌)
  fin_cases j
  · left
    rw [stdSimplex.mem_face_iff]; intro k
    rw [Finset.mem_compl, Finset.mem_singleton]
    have hk := hj k; rw [Finset.mem_compl, Finset.mem_singleton] at hk
    change (0 : Fin 4).succAbove (s k) ≠ 1
    generalize s k = a at hk; fin_cases a <;> simp at hk ⊢
  · exact (hjne rfl).elim
  · right
    rw [stdSimplex.mem_face_iff]; intro k
    rw [Finset.mem_compl, Finset.mem_singleton]
    have hk := hj k; rw [Finset.mem_compl, Finset.mem_singleton] at hk
    change (0 : Fin 4).succAbove (s k) ≠ 3
    generalize s k = a at hk; fin_cases a <;> simp at hk ⊢

private theorem horn32_eq_cellSpineFace_sup_range_δ0 :
    Λ[3, 2] = cellSpineFace.{v} ⊔ Subcomplex.range (stdSimplex.δ (0 : Fin 4)) := by
  ext ⟨d⟩ s
  induction d using SimplexCategory.rec with | _ d
  simp only [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion, cellSpineFace,
    Subfunctor.max_obj, Set.mem_union, stdSimplex.mem_face_iff, Finset.mem_compl,
    Finset.mem_singleton, Subfunctor.range_obj, Set.mem_range]
  constructor
  · rintro ⟨⟨j, hjne⟩, hj⟩
    fin_cases j
    · right
      have hNo0 : ∀ k, s k ≠ 0 := fun k ↦ hj k
      let s' : Fin (d + 1) → Fin 3 := fun k ↦ (s k).pred (hNo0 k)
      have hs'Mono : Monotone s' := by
        intro a b hab
        have := (stdSimplex.objEquiv s).toOrderHom.monotone hab
        change (s a).pred _ ≤ (s b).pred _
        exact Fin.pred_le_pred_iff.2 this
      refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨s', hs'Mono⟩), ?_⟩
      apply stdSimplex.ext; intro k
      change (0 : Fin 4).succAbove ((s k).pred (hNo0 k)) = s k
      exact Fin.succ_pred (s k) (hNo0 k)
    · exact Or.inl (Or.inl hj)
    · exact (hjne rfl).elim
    · exact Or.inl (Or.inr hj)
  · rintro ((h1 | h3) | ⟨t, rfl⟩)
    · exact ⟨⟨1, by decide⟩, h1⟩
    · exact ⟨⟨3, by decide⟩, h3⟩
    · refine ⟨⟨0, by decide⟩, fun k ↦ ?_⟩
      change (0 : Fin 4).succAbove (t k) ≠ 0
      exact Fin.succ_ne_zero _

/-- Every `categoricalFibrations` lifts against `cellSpineFace.ι : d₁ ∪ d₃ ↪ Δ[3]` via a 2-step
inner horn fill (`Λ[2, 1]` on face `d₀ = {1, 2, 3}`, then `Λ[3, 2]` on `Δ[3]`). -/
private theorem hasLiftingProperty_cellSpineFace_of_categoricalFibrations
    {X Y : SSet.{v}} {p : X ⟶ Y} (hp : SSet.categoricalFibrations p) :
    HasLiftingProperty cellSpineFace.{v}.ι p := by
  classical
  have hInner : InnerFibration p := innerFibration_of_categoricalFibrations hp
  refine ⟨fun {f g} sq ↦ ?_⟩
  let δ0 : (Δ[2] : SSet.{v}) ⟶ Δ[3] := stdSimplex.δ (0 : Fin 4)
  let f21 : (Λ[2, 1] : SSet.{v}) ⟶ X :=
    Subcomplex.lift (Λ[2, 1].ι ≫ δ0) horn21_comp_δ0_le_cellSpineFace ≫ f
  have sq21 : CommSq f21 (Λ[2, 1].ι : (Λ[2, 1] : SSet.{v}) ⟶ Δ[2]) p (δ0 ≫ g) := by
    refine ⟨?_⟩
    rw [Category.assoc, sq.w, ← Category.assoc, Subcomplex.lift_ι, Category.assoc]
  obtain ⟨l0, hl0Left, hl0Right⟩ :=
    (hInner.mem _ (innerHornInclusions.intro (1 : Fin 3) (by decide) (by decide))).sq_hasLift sq21
  have hAgree0 : ∀ {d : SimplexCategoryᵒᵖ} (t : (Δ[2] : SSet.{v}).obj d)
      (ht : δ0.app d t ∈ cellSpineFace.{v}.obj d),
      l0.app d t = f.app d ⟨δ0.app d t, ht⟩ := by
    intro d t ht
    obtain ⟨⟨k⟩⟩ := d
    have htHorn : t ∈ Λ[2, 1].obj (Opposite.op ⦋k⦌) := by
      rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
      rcases ht with h1 | h3
      · rw [stdSimplex.mem_face_iff] at h1
        refine ⟨⟨0, by decide⟩, ?_⟩
        rw [stdSimplex.mem_face_iff]; intro i
        rw [Finset.mem_compl, Finset.mem_singleton]
        intro hi0
        have := h1 i; rw [Finset.mem_compl, Finset.mem_singleton] at this
        change (0 : Fin 4).succAbove (t i) ≠ 1 at this
        rw [hi0] at this; exact this rfl
      · rw [stdSimplex.mem_face_iff] at h3
        refine ⟨⟨2, by decide⟩, ?_⟩
        rw [stdSimplex.mem_face_iff]; intro i
        rw [Finset.mem_compl, Finset.mem_singleton]
        intro hi2
        have := h3 i; rw [Finset.mem_compl, Finset.mem_singleton] at this
        change (0 : Fin 4).succAbove (t i) ≠ 3 at this
        rw [hi2] at this; exact this rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hl0Left (Opposite.op ⦋k⦌)) ⟨t, htHorn⟩
  have hMonoδ0 : Mono δ0 := inferInstance
  have hMemHorn32 {d : SimplexCategoryᵒᵖ} {x : (Δ[3] : SSet.{v}).obj d}
      (hx : x ∈ Λ[3, 2].obj d) (hNot : x ∉ cellSpineFace.{v}.obj d) :
      x ∈ (Subcomplex.range δ0).obj d := by
    rw [horn32_eq_cellSpineFace_sup_range_δ0] at hx
    exact hx.resolve_left hNot
  let f32 : (Λ[3, 2] : SSet.{v}) ⟶ X :=
    { app d := ↾fun s ↦
        if hs : s.1 ∈ cellSpineFace.{v}.obj d then f.app d ⟨s.1, hs⟩
        else l0.app d (hMemHorn32 s.2 hs).choose
      naturality {d e} φ := by
        apply ConcreteCategory.hom_ext
        intro s
        change (if hs' : (Δ[3] : SSet.{v}).map φ s.1 ∈ cellSpineFace.{v}.obj e then _ else _) =
          X.map φ (if hs : s.1 ∈ cellSpineFace.{v}.obj d then _ else _)
        by_cases hs : s.1 ∈ cellSpineFace.{v}.obj d
        · have hs' : (Δ[3] : SSet.{v}).map φ s.1 ∈ cellSpineFace.{v}.obj e :=
            cellSpineFace.{v}.map φ hs
          simp only [hs, hs', ↓reduceDIte]
          exact ConcreteCategory.congr_hom (f.naturality φ) ⟨s.1, hs⟩
        · simp only [hs, ↓reduceDIte]
          have hs0 := hMemHorn32 s.2 hs
          set t := hs0.choose
          have ht : δ0.app d t = s.1 := hs0.choose_spec
          have hMap : δ0.app e ((Δ[2] : SSet.{v}).map φ t) = (Δ[3] : SSet.{v}).map φ s.1 := by
            rw [← ht]; exact (ConcreteCategory.congr_hom (δ0.naturality φ) t).symm
          by_cases hs' : (Δ[3] : SSet.{v}).map φ s.1 ∈ cellSpineFace.{v}.obj e
          · simp only [hs', ↓reduceDIte]
            have hNat0 := ConcreteCategory.congr_hom (l0.naturality φ) t
            refine (Eq.trans ?_ hNat0)
            have hAg := hAgree0 ((Δ[2] : SSet.{v}).map φ t) (hMap.symm ▸ hs')
            refine (Eq.trans ?_ hAg.symm)
            congr 1; exact Subtype.ext hMap.symm
          · simp only [hs', ↓reduceDIte]
            have hs0' := hMemHorn32 (Λ[3, 2].map φ s.2) hs'
            have hEqT : hs0'.choose = (Δ[2] : SSet.{v}).map φ t := by
              have hInj := (mono_iff_injective (δ0.app e)).1
                ((NatTrans.mono_iff_mono_app δ0).1 hMonoδ0 e)
              exact hInj (hs0'.choose_spec.trans hMap.symm)
            rw [hEqT]
            exact ConcreteCategory.congr_hom (l0.naturality φ) t }
  have sq32 : CommSq f32 (Λ[3, 2].ι : (Λ[3, 2] : SSet.{v}) ⟶ Δ[3]) p g := by
    refine ⟨?_⟩
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    change p.app d (if hs : s.1 ∈ cellSpineFace.{v}.obj d then _ else _) = g.app d s.1
    by_cases hs : s.1 ∈ cellSpineFace.{v}.obj d
    · simp only [hs, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d) ⟨s.1, hs⟩
    · simp only [hs, ↓reduceDIte]
      have hs0 := hMemHorn32 s.2 hs
      have hVal := ConcreteCategory.congr_hom (NatTrans.congr_app hl0Right d) hs0.choose
      exact hVal.trans (congrArg (g.app d) hs0.choose_spec)
  obtain ⟨l, hlLeft, hlRight⟩ :=
    (hInner.mem _ (innerHornInclusions.intro (2 : Fin 4) (by decide) (by decide))).sq_hasLift sq32
  have hlLeft' : Λ[3, 2].ι ≫ l = f32 := hlLeft
  refine ⟨⟨l, ?_, hlRight⟩⟩
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
  have hsHorn : s.1 ∈ Λ[3, 2].obj d := by rw [horn32_eq_cellSpineFace_sup_range_δ0]; exact Or.inl s.2
  have hVal := ConcreteCategory.congr_hom (NatTrans.congr_app hlLeft' d) ⟨s.1, hsHorn⟩
  change l.app d s.1 = f.app d s
  refine hVal.trans ?_
  change (if hs : s.1 ∈ cellSpineFace.{v}.obj d then _ else _) = f.app d s
  simp only [s.2, ↓reduceDIte]; rfl

/-- `spineConeSub ↪ midConeSub` is a Joyal trivial cofibration (hence a categorical equivalence). -/
private theorem categoricalEquivalences_spine_to_mid :
    SSet.categoricalEquivalences (Subcomplex.homOfLE (le_sup_left : spineConeSub.{v} ≤ midConeSub.{v})) := by
  classical
  let : ModelCategory SSet.{v} := joyalModelCategory.{v}
  suffices hTriv : trivialCofibrations SSet.{v}
      (Subcomplex.homOfLE (le_sup_left : spineConeSub.{v} ≤ midConeSub.{v})) from
    (joyalModelCategory_classes.{v}.2.1 ▸ hTriv.2)
  rw [← fibrations_llp]
  intro X Y p hpFib
  have hp : SSet.categoricalFibrations p := joyalModelCategory_classes.{v}.2.2 ▸ hpFib
  refine ⟨fun {f g} sq ↦ ?_⟩
  -- Lift each 3-cell `cellSimplex n` independently against `p` along `cellSpineFace.ι`.
  have hCellLift (n : ℕ) :
      ∃ l : (Δ[3] : SSet.{v}) ⟶ X,
        cellSpineFace.{v}.ι ≫ l =
          Subcomplex.lift (cellSpineFace.{v}.ι ≫ cellSimplex.{v} n) (by
            rw [cellSpineFace_eq_preimage n]
            rintro d _ ⟨s, rfl⟩; exact s.2) ≫ f ∧
        l ≫ p =
          Subcomplex.lift (cellSimplex.{v} n) (by
            rintro d _ ⟨s, rfl⟩
            exact Or.inr (by rw [Subfunctor.iSup_obj, Set.mem_iUnion]; exact ⟨n, ⟨s, rfl⟩⟩)) ≫ g := by
    have sqN : CommSq
        (Subcomplex.lift (cellSpineFace.{v}.ι ≫ cellSimplex.{v} n) (by
          rw [cellSpineFace_eq_preimage n]; rintro d _ ⟨s, rfl⟩; exact s.2) ≫ f)
        cellSpineFace.{v}.ι p
        (Subcomplex.lift (cellSimplex.{v} n) (by
          rintro d _ ⟨s, rfl⟩
          exact Or.inr (by rw [Subfunctor.iSup_obj, Set.mem_iUnion]; exact ⟨n, ⟨s, rfl⟩⟩)) ≫ g) := by
      refine ⟨?_⟩
      rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc]
      congr 1
    obtain ⟨⟨hl⟩⟩ := (hasLiftingProperty_cellSpineFace_of_categoricalFibrations hp).sq_hasLift sqN
    exact ⟨hl.l, hl.fac_left, hl.fac_right⟩
  let lCell (n : ℕ) : (Δ[3] : SSet.{v}) ⟶ X := (hCellLift n).choose
  have hlCellLeft (n : ℕ) := (hCellLift n).choose_spec.1
  have hlCellRight (n : ℕ) := (hCellLift n).choose_spec.2
  -- Glue `f` on `spineConeSub` and `lCell n` on `cellSub n` to `l : midConeSub ⟶ X`.
  have hCellAgree (n : ℕ) {d : SimplexCategoryᵒᵖ} (s : (Δ[3] : SSet.{v}).obj d)
      (hs : (cellSimplex.{v} n).app d s ∈ spineConeSub.{v}.obj d) :
      (lCell n).app d s = f.app d ⟨(cellSimplex.{v} n).app d s, hs⟩ := by
    have hsFace : s ∈ cellSpineFace.{v}.obj d := by
      rw [cellSpineFace_eq_preimage n]; exact hs
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hlCellLeft n) d) ⟨s, hsFace⟩
  let l : (midConeSub.{v} : SSet.{v}) ⟶ X :=
    { app d := ↾fun x ↦
        if hx : x.1 ∈ spineConeSub.{v}.obj d then f.app d ⟨x.1, hx⟩
        else
          have hxCell : ∃ n, x.1 ∈ (cellSub.{v} n).obj d := by
            have h := x.2.resolve_left hx
            rw [Subfunctor.iSup_obj, Set.mem_iUnion] at h; exact h
          (lCell hxCell.choose).app d hxCell.choose_spec.choose
      naturality {d e} φ := by
        apply ConcreteCategory.hom_ext; intro x
        change (if hx' : (nerve TowerConePoset.{v}).map φ x.1 ∈ spineConeSub.{v}.obj e then _ else _) =
          X.map φ (if hx : x.1 ∈ spineConeSub.{v}.obj d then _ else _)
        by_cases hx : x.1 ∈ spineConeSub.{v}.obj d
        · have hx' : (nerve TowerConePoset.{v}).map φ x.1 ∈ spineConeSub.{v}.obj e :=
            spineConeSub.{v}.map φ hx
          simp only [hx, hx', ↓reduceDIte]
          exact ConcreteCategory.congr_hom (f.naturality φ) ⟨x.1, hx⟩
        · simp only [hx, ↓reduceDIte]
          have hxCell : ∃ n, x.1 ∈ (cellSub.{v} n).obj d := by
            have h := x.2.resolve_left hx; rw [Subfunctor.iSup_obj, Set.mem_iUnion] at h; exact h
          set n := hxCell.choose
          set s := hxCell.choose_spec.choose
          have hs : (cellSimplex.{v} n).app d s = x.1 := hxCell.choose_spec.choose_spec
          have hMap : (cellSimplex.{v} n).app e ((Δ[3] : SSet.{v}).map φ s) =
              (nerve TowerConePoset.{v}).map φ x.1 := by
            rw [← hs]; exact (ConcreteCategory.congr_hom ((cellSimplex.{v} n).naturality φ) s).symm
          by_cases hx' : (nerve TowerConePoset.{v}).map φ x.1 ∈ spineConeSub.{v}.obj e
          · simp only [hx', ↓reduceDIte]
            have hNat := ConcreteCategory.congr_hom ((lCell n).naturality φ) s
            refine Eq.trans ?_ hNat
            have hAg := hCellAgree n ((Δ[3] : SSet.{v}).map φ s) (hMap.symm ▸ hx')
            refine Eq.trans ?_ hAg.symm
            congr 1; exact Subtype.ext hMap.symm
          · simp only [hx', ↓reduceDIte]
            have hxCell' : ∃ m, (nerve TowerConePoset.{v}).map φ x.1 ∈ (cellSub.{v} m).obj e :=
              ⟨n, (Δ[3] : SSet.{v}).map φ s, hMap⟩
            have hEqN : hxCell'.choose = n := by
              by_contra hne
              exact hx' (cellSub_inf_cellSub_le_spine hne e ⟨hxCell'.choose_spec,
                ⟨(Δ[3] : SSet.{v}).map φ s, hMap⟩⟩)
            have hEqS : ∀ (m : ℕ) (hm : m = n)
                (hmMem : ∃ a, (cellSimplex.{v} m).app e a = (nerve TowerConePoset.{v}).map φ x.1),
                (lCell m).app e hmMem.choose = (lCell n).app e ((Δ[3] : SSet.{v}).map φ s) := by
              intro m hm hmMem
              subst hm
              have hInj := (mono_iff_injective ((cellSimplex.{v} n).app e)).1
                ((NatTrans.mono_iff_mono_app (cellSimplex.{v} n)).1 (mono_cellSimplex n) e)
              rw [hInj (hmMem.choose_spec.trans hMap.symm)]
            rw [hEqS hxCell'.choose hEqN hxCell'.choose_spec]
            exact ConcreteCategory.congr_hom ((lCell n).naturality φ) s }
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    change (if hx : x.1 ∈ spineConeSub.{v}.obj d then _ else _) = f.app d x
    simp only [x.2, ↓reduceDIte]; rfl
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    change p.app d (if hx : x.1 ∈ spineConeSub.{v}.obj d then _ else _) = g.app d x
    by_cases hx : x.1 ∈ spineConeSub.{v}.obj d
    · simp only [hx, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d) ⟨x.1, hx⟩
    · simp only [hx, ↓reduceDIte]
      have hxCell : ∃ n, x.1 ∈ (cellSub.{v} n).obj d := by
        have h := x.2.resolve_left hx; rw [Subfunctor.iSup_obj, Set.mem_iUnion] at h; exact h
      have hVal := ConcreteCategory.congr_hom (NatTrans.congr_app (hlCellRight hxCell.choose) d)
        hxCell.choose_spec.choose
      exact hVal.trans (congrArg (g.app d) (Subtype.ext hxCell.choose_spec.choose_spec))

private def subcomplexIsoOfEq {X : SSet.{v}} {A B : X.Subcomplex} (h : A = B) :
    (A : SSet.{v}) ≅ (B : SSet.{v}) where
  hom := Subcomplex.homOfLE h.le
  inv := Subcomplex.homOfLE h.ge
  hom_inv_id := by apply (cancel_mono A.ι).1; simp
  inv_hom_id := by apply (cancel_mono B.ι).1; simp

private theorem subcomplex_range_comp_of_isIso {A B C : SSet.{v}} (e : A ⟶ B) [IsIso e]
    (f : B ⟶ C) : Subcomplex.range (e ≫ f) = Subcomplex.range f := by
  ext d x
  simp only [Subfunctor.range_obj, Set.mem_range]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨e.app d a, rfl⟩
  · rintro ⟨b, rfl⟩
    refine ⟨(inv e).app d b, ?_⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id e) d) b
    change f.app d (e.app d ((inv e).app d b)) = f.app d b
    exact congrArg (f.app d) h

/-- The `n`-th edge `(n + 1) → n` in `nerve NatTower.{v}`. -/
private def natTowerEdge (n : ℕ) : (Δ[1] : SSet.{v}) ⟶ nerve NatTower.{v} :=
  let v : Fin 2 → ULift.{v} ℕ := fun i ↦ match i with
    | 0 => ULift.up (n + 1)
    | 1 => ULift.up n
  have hv : ∀ {i j : Fin 2}, i ≤ j → v j ≤ v i := fun {i j} hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [v]
    · exact le_rfl
    · exact ULift.up_le.2 (Nat.le_succ n)
    · exact absurd hij (by decide)
    · exact le_rfl
  (stdSimplex.isoNerve 1).hom ≫ nerveMap
    { obj x := Opposite.op (v x.down)
      map h := (homOfLE (X := ULift.{v} ℕ) (hv (ULift.up_le.1 (leOfHom h)))).op }

private theorem natTowerEdge_obj (n : ℕ) {d : ℕ} (s : (Δ[1] : SSet.{v}) _⦋d⦌) (k : Fin (d + 1)) :
    ((natTowerEdge.{v} n).app (Opposite.op ⦋d⦌) s).obj k =
      match s k with
      | 0 => towerStage (n + 1)
      | 1 => towerStage n := by
  have hL : ((natTowerEdge.{v} n).app (Opposite.op ⦋d⦌) s).obj k =
      Opposite.op (match s k with
        | 0 => ULift.up (n + 1)
        | 1 => ULift.up n) := rfl
  rw [hL]
  generalize s k = a; fin_cases a <;> rfl

/-- The `n`-th 2-simplex `(apex, n + 1, n)` in `nerve TowerConePoset.{v}`. -/
private def spine2Simplex (n : ℕ) : (Δ[2] : SSet.{v}) ⟶ nerve TowerConePoset.{v} :=
  let v : Fin 3 → TowerConePoset.{v} := fun i ↦ match i with
    | 0 => .apex
    | 1 => .stage (ULift.up (n + 1))
    | 2 => .stage (ULift.up n)
  have hv : Monotone v := by
    have hSt (a b : ℕ) (h : b ≤ a) :
        (TowerConePoset.stage (ULift.up.{v} a)) ≤ .stage (ULift.up.{v} b) := h
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [v]
    all_goals first | trivial | exact hSt _ _ (by omega)
  (stdSimplex.isoNerve 2).hom ≫ nerveMap
    { obj x := v x.down
      map h := homOfLE (X := TowerConePoset.{v}) (hv (ULift.up_le.1 (leOfHom h))) }

private theorem spine2Simplex_obj (n : ℕ) {d : ℕ} (s : (Δ[2] : SSet.{v}) _⦋d⦌) (k : Fin (d + 1)) :
    ((spine2Simplex.{v} n).app (Opposite.op ⦋d⦌) s).obj k =
      match s k with
      | 0 => .apex
      | 1 => .stage (ULift.up (n + 1))
      | 2 => .stage (ULift.up n) :=
  rfl

private theorem range_op_natSpine_eq_iSup :
    Subcomplex.range (SSet.opFunctor.map natSpine.{v}.ι ≫ (nerveOpIso (ULift.{v} ℕ)).inv) =
      ⨆ n : ℕ, Subcomplex.range (natTowerEdge.{v} n) := by
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ d
  simp only [Subfunctor.range_obj, Set.mem_range, Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨u, rfl⟩
    have hProp := (opObjEquiv u).property
    rw [mem_natSpine_iff] at hProp
    set n := ((opObjEquiv u).1.obj 0).down
    have hBound : ((opObjEquiv u).1.obj (Fin.last d)).down ≤ n + 1 := hProp
    let sFun : Fin (d + 1) → Fin 2 := fun k ↦
      if ((opObjEquiv u).1.obj k.rev).down = n + 1 then 0 else 1
    have hsMono : Monotone sFun := by
      intro i j hij
      have hle : ((opObjEquiv u).1.obj j.rev).down ≤ ((opObjEquiv u).1.obj i.rev).down :=
        leOfHom (X := ULift.{v} ℕ) ((opObjEquiv u).1.map (homOfLE (Fin.rev_le_rev.2 hij)))
      dsimp only [sFun]
      split_ifs with h1 h2
      · exact le_rfl
      · exact by decide
      · exfalso
        have hL : ((opObjEquiv u).1.obj i.rev).down ≤ ((opObjEquiv u).1.obj (Fin.last d)).down :=
          leOfHom (X := ULift.{v} ℕ) ((opObjEquiv u).1.map (homOfLE (Fin.le_last i.rev)))
        omega
      · exact le_rfl
    refine ⟨n, stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨sFun, hsMono⟩), ?_⟩
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [natTowerEdge_obj]
    change (match sFun k with
      | 0 => towerStage (n + 1)
      | 1 => towerStage n) = Opposite.op ((opObjEquiv u).1.obj k.rev)
    have h0 : n ≤ ((opObjEquiv u).1.obj k.rev).down :=
      leOfHom (X := ULift.{v} ℕ) ((opObjEquiv u).1.map (homOfLE (Fin.zero_le k.rev)))
    have hL : ((opObjEquiv u).1.obj k.rev).down ≤ ((opObjEquiv u).1.obj (Fin.last d)).down :=
      leOfHom (X := ULift.{v} ℕ) ((opObjEquiv u).1.map (homOfLE (Fin.le_last k.rev)))
    dsimp only [sFun]
    split_ifs with h1
    · exact congrArg Opposite.op (ULift.ext h1.symm)
    · have hEq : n = ((opObjEquiv u).1.obj k.rev).down := by omega
      exact congrArg Opposite.op (ULift.ext hEq)
  · rintro ⟨n, s, rfl⟩
    let yObj : Fin (d + 1) → ULift.{v} ℕ := fun k ↦
      ULift.up (if s k.rev = 0 then n + 1 else n)
    have hyMono : Monotone yObj := by
      intro i j hij
      have hle : s j.rev ≤ s i.rev := (stdSimplex.objEquiv s).toOrderHom.monotone (Fin.rev_le_rev.2 hij)
      dsimp only [yObj]; apply ULift.up_le.2
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hVal : (s j.rev).val ≤ (s i.rev).val := hle
        rw [h1] at hVal
        have hZero : (0 : Fin 2).val = 0 := rfl
        rw [hZero] at hVal
        exact h2 (Fin.ext (Nat.eq_zero_of_le_zero hVal))
      · omega
      · exact le_rfl
    let y : (nerve (ULift.{v} ℕ)) _⦋d⦌ :=
      { obj := yObj, map f := homOfLE (X := ULift.{v} ℕ) (hyMono (leOfHom f)) }
    have hyMem : y ∈ natSpine.{v}.obj (Opposite.op ⦋d⦌) := by
      rw [mem_natSpine_iff]
      dsimp only [y, yObj]
      split_ifs <;> omega
    refine ⟨opObjEquiv.symm ⟨y, hyMem⟩, ?_⟩
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [natTowerEdge_obj]
    change Opposite.op (yObj k.rev) = _
    dsimp only [yObj]
    rw [Fin.rev_rev]
    generalize s k = a
    fin_cases a <;> rfl

private theorem joinStdIso_natTowerEdge_eq_spine2Simplex (n : ℕ) :
    (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ natTowerEdge.{v} n) ≫
      towerConePosetIso.{v}.hom = spine2Simplex.{v} n := by
  let g : (Δ[2] : SSet.{v}) ⟶ nerve TowerConePoset.{v} :=
    (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ natTowerEdge.{v} n) ≫
      towerConePosetIso.{v}.hom
  change g = spine2Simplex.{v} n
  have hInlEq : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ := by
    ext t; fin_cases t; rfl
  have hInrEq : SimplexCategory.δ (0 : Fin 3) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ := by
    ext t; fin_cases t <;> rfl
  apply SSet.yonedaEquiv.injective
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases k
  · have h0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ (simplicialJoinStdIso 0 1).inv =
        simplicialJoinInl (Δ[0] : SSet.{v}) Δ[1] := by
      rw [hInlEq, Iso.comp_inv_eq]; exact (simplicialJoinStdIso_inl 0 1).symm
    have hApp := congrArg (fun z : (nerve TowerConePoset.{v}) _⦋0⦌ ↦ z.obj 0)
      (SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) g)
    refine hApp.trans ?_
    dsimp only [g]
    have hInlNat : simplicialJoinInl (Δ[0] : SSet.{v}) Δ[1] ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ natTowerEdge.{v} n) =
        simplicialLeftConePoint.app (nerve NatTower.{v}) :=
      (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
        (𝟙 (Δ[0] : SSet.{v})) (natTowerEdge.{v} n)).trans (by rw [Category.id_comp]; rfl)
    rw [← Category.assoc, h0, ← Category.assoc, hInlNat]
    change (SSet.yonedaEquiv (simplicialLeftConePoint.app (nerve NatTower.{v}) ≫
      nerveLeftCone towerConeInPoset.{v})).obj 0 = _
    rw [simplicialLeftConePoint_nerveLeftCone]; rfl
  · have h12 : stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ (simplicialJoinStdIso 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{v}) Δ[1] := by
      rw [Iso.comp_inv_eq, hInrEq]; exact (simplicialJoinStdIso_inr 0 1).symm
    have hApp := congrArg (fun z : (nerve TowerConePoset.{v}) _⦋1⦌ ↦ z.obj 0)
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 3)) g)
    refine hApp.trans ?_
    dsimp only [g]
    have hInrNat : simplicialJoinInr (Δ[0] : SSet.{v}) Δ[1] ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ natTowerEdge.{v} n) =
        natTowerEdge.{v} n ≫ simplicialLeftConeDiagram.app (nerve NatTower.{v}) :=
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
        (𝟙 (Δ[0] : SSet.{v})) (natTowerEdge.{v} n)
    rw [← Category.assoc, h12, ← Category.assoc, hInrNat]
    change (SSet.yonedaEquiv (natTowerEdge.{v} n ≫
      simplicialLeftConeDiagram.app (nerve NatTower.{v}) ≫
      nerveLeftCone towerConeInPoset.{v})).obj 0 = _
    rw [simplicialLeftConeDiagram_nerveLeftCone]
    change ((nerveMap towerConeIncl.{v}).app _ (SSet.yonedaEquiv (natTowerEdge.{v} n))).obj 0 = _
    rfl
  · have h12 : stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ (simplicialJoinStdIso 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{v}) Δ[1] := by
      rw [Iso.comp_inv_eq, hInrEq]; exact (simplicialJoinStdIso_inr 0 1).symm
    have hApp := congrArg (fun z : (nerve TowerConePoset.{v}) _⦋1⦌ ↦ z.obj 1)
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 3)) g)
    refine hApp.trans ?_
    dsimp only [g]
    have hInrNat : simplicialJoinInr (Δ[0] : SSet.{v}) Δ[1] ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ natTowerEdge.{v} n) =
        natTowerEdge.{v} n ≫ simplicialLeftConeDiagram.app (nerve NatTower.{v}) :=
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
        (𝟙 (Δ[0] : SSet.{v})) (natTowerEdge.{v} n)
    rw [← Category.assoc, h12, ← Category.assoc, hInrNat]
    change (SSet.yonedaEquiv (natTowerEdge.{v} n ≫
      simplicialLeftConeDiagram.app (nerve NatTower.{v}) ≫
      nerveLeftCone towerConeInPoset.{v})).obj 1 = _
    rw [simplicialLeftConeDiagram_nerveLeftCone]
    change ((nerveMap towerConeIncl.{v}).app _ (SSet.yonedaEquiv (natTowerEdge.{v} n))).obj 1 = _
    rfl

private theorem iSup_spine2Simplex_eq_spineConeSub :
    (⨆ n : ℕ, Subcomplex.range (spine2Simplex.{v} n)) = spineConeSub.{v} := by
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ d
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj, Set.mem_range]
  constructor
  · rintro ⟨n, s, rfl⟩ i j
    rw [spine2Simplex_obj, spine2Simplex_obj]
    generalize s i = a; generalize s j = b
    fin_cases a <;> fin_cases b <;> dsimp only at *
    all_goals try trivial
    all_goals omega
  · intro hx
    by_cases hStage : ∃ k : Fin (d + 1), ∃ m : ULift.{v} ℕ, x.obj k = .stage m
    · obtain ⟨k₀, m₀, hk₀⟩ := hStage
      have hLast : ∃ m₁ : ULift.{v} ℕ, x.obj (Fin.last d) = .stage m₁ := by
        have hle := leOfHom (x.map (homOfLE (Fin.le_last k₀)))
        rw [hk₀] at hle
        cases hxL : x.obj (Fin.last d) with
        | apex => rw [hxL] at hle; exact False.elim hle
        | stage m₁ => exact ⟨m₁, rfl⟩
      obtain ⟨m₁, hm₁⟩ := hLast
      let sFun : Fin (d + 1) → Fin 3 := fun k ↦ match x.obj k with
        | .apex => 0
        | .stage m => if m.down = m₁.down + 1 then 1 else 2
      have hsMono : Monotone sFun := by
        intro i j hij
        have hle := leOfHom (x.map (homOfLE hij))
        dsimp only [sFun]
        cases hxi : x.obj i with
        | apex => simp
        | stage mi =>
          cases hxj : x.obj j with
          | apex => rw [hxi, hxj] at hle; exact False.elim hle
          | stage mj =>
            rw [hxi, hxj] at hle; change mj.down ≤ mi.down at hle
            have h1 := hx i (Fin.last d); rw [hxi, hm₁] at h1
            have h2 := leOfHom (x.map (homOfLE (Fin.le_last j))); rw [hxj, hm₁] at h2
            change m₁.down ≤ mj.down at h2
            dsimp only at h1 ⊢
            split_ifs <;> omega
      refine ⟨m₁.down, stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨sFun, hsMono⟩), ?_⟩
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [spine2Simplex_obj]
      change (match sFun k with
        | 0 => TowerConePoset.apex
        | 1 => .stage (ULift.up (m₁.down + 1))
        | 2 => .stage (ULift.up m₁.down)) = _
      dsimp only [sFun]
      cases hxk : x.obj k with
      | apex => rfl
      | stage m =>
        have h1 := hx k (Fin.last d); rw [hxk, hm₁] at h1
        have h2 := leOfHom (x.map (homOfLE (Fin.le_last k))); rw [hxk, hm₁] at h2
        change m₁.down ≤ m.down at h2
        dsimp only at h1 ⊢
        split_ifs with hEq
        · exact congrArg TowerConePoset.stage (ULift.ext hEq.symm)
        · apply congrArg TowerConePoset.stage; apply ULift.ext
          change m₁.down = m.down; omega
    · refine ⟨0, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋2⦌ 0), ?_⟩
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [spine2Simplex_obj]
      cases hxk : x.obj k with
      | apex => rfl
      | stage m => exact (hStage ⟨k, m, hxk⟩).elim

/-- `spineConeSub.ι : spineConeSub ↪ nerve TowerConePoset` is a categorical equivalence. -/
private theorem categoricalEquivalences_spineConeSub_ι :
    SSet.categoricalEquivalences spineConeSub.{v}.ι := by
  have hNatOp : SSet.categoricalEquivalences (SSet.opFunctor.map natSpine.{v}.ι) :=
    (SSet.categoricalEquivalences_op_iff natSpine.{v}.ι).2
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
        isCategoricalEquivalence_natSpine_ι)
  let eOpNerve : (nerve (ULift.{v} ℕ)).op ≅ nerve NatTower.{v} :=
    (nerveOpIso (ULift.{v} ℕ)).symm
  let fR : natSpine.{v}.toSSet.op ⟶ nerve NatTower.{v} :=
    SSet.opFunctor.map natSpine.{v}.ι ≫ eOpNerve.hom
  have hConeMap : SSet.categoricalEquivalences
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ fR)) :=
    categoricalEquivalences_simplicialJoin_map (SSet.categoricalEquivalences.id_mem _)
      (SSet.categoricalEquivalences.comp_mem _ _ hNatOp (SSet.categoricalEquivalences.of_isIso _))
  let φ : simplicialLeftCone natSpine.{v}.toSSet.op ⟶ nerve TowerConePoset.{v} :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ fR) ≫ towerConePosetIso.{v}.hom
  have hφCat : SSet.categoricalEquivalences φ :=
    SSet.categoricalEquivalences.comp_mem _ _ hConeMap (SSet.categoricalEquivalences.of_isIso _)
  have : Mono (SSet.opFunctor.map natSpine.{v}.ι) := by
    let : SSet.opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    exact Functor.map_mono SSet.opFunctor natSpine.{v}.ι
  have : Mono fR := mono_comp (SSet.opFunctor.map natSpine.{v}.ι) eOpNerve.hom
  have : Mono (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ fR)) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono (𝟙 (Δ[0] : SSet.{v})) fR
  have : Mono φ := mono_comp (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ fR))
    towerConePosetIso.{v}.hom
  let A : ℕ → (nerve NatTower.{v}).Subcomplex := fun n ↦ Subcomplex.range (natTowerEdge.{v} n)
  have hSpineRange : Subcomplex.range fR = ⨆ n, A n := range_op_natSpine_eq_iSup
  have hRangeMid : Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ fR)) =
      ⨆ n : ℕ, Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ natTowerEdge.{v} n)) := by
    let e : natSpine.{v}.toSSet.op ≅ (⨆ n, A n : (nerve NatTower.{v}).Subcomplex).toSSet :=
      asIso (Subcomplex.toRange fR) ≪≫ subcomplexIsoOfEq hSpineRange
    have he : e.hom ≫ (⨆ n, A n).ι = fR := by
      dsimp only [e, subcomplexIsoOfEq]
      rw [Iso.trans_hom, Category.assoc, Subcomplex.homOfLE_ι, asIso_hom, Subcomplex.toRange_ι]
    have hFac1 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ fR) =
        (simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{v})).prod e)).hom ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (⨆ n, A n).ι) := by
      rw [Functor.mapIso_hom, ← Functor.map_comp]
      exact congrArg simplicialJoinBifunctor.map (Prod.ext (Category.id_comp _).symm he.symm)
    rw [hFac1, subcomplex_range_comp_of_isIso]
    refine (simplicialJoin_range_iSup_right (Δ[0] : SSet.{v}) A).trans (iSup_congr fun n ↦ ?_)
    have : Mono (natTowerEdge.{v} n) := by
      rw [NatTrans.mono_iff_mono_app]
      rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ d
      rw [mono_iff_injective]; intro s t hst
      apply stdSimplex.ext; intro k
      have hk := congrArg (fun z : ComposableArrows NatTower.{v} d ↦ (z.obj k).unop.down) hst
      rw [natTowerEdge_obj, natTowerEdge_obj] at hk
      generalize hs : s k = a at hk; generalize ht : t k = b at hk
      fin_cases a <;> fin_cases b <;> dsimp only at hk
      · rfl
      · omega
      · omega
      · rfl
    have hFacN : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ natTowerEdge.{v} n) =
        (simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{v})).prod
          (asIso (Subcomplex.toRange (natTowerEdge.{v} n))))).hom ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (A n).ι) := by
      rw [Functor.mapIso_hom, ← Functor.map_comp]
      exact congrArg simplicialJoinBifunctor.map
        (Prod.ext (Category.id_comp _).symm (Subcomplex.toRange_ι _).symm)
    rw [hFacN, subcomplex_range_comp_of_isIso]; rfl
  have hRange : Subcomplex.range φ = spineConeSub.{v} := by
    rw [← iSup_spine2Simplex_eq_spineConeSub]
    ext ⟨d⟩ x
    induction d using SimplexCategory.rec with | _ d
    simp only [Subfunctor.range_obj, Set.mem_range, Subfunctor.iSup_obj, Set.mem_iUnion]
    constructor
    · rintro ⟨s, rfl⟩
      have hsMem : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ fR)).app (Opposite.op ⦋d⦌) s ∈
          (⨆ n : ℕ, Subcomplex.range (simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{v}) ×ₘ natTowerEdge.{v} n))).obj (Opposite.op ⦋d⦌) := by
        rw [← hRangeMid]; exact ⟨s, rfl⟩
      rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hsMem
      obtain ⟨n, t, ht⟩ := hsMem
      refine ⟨n, (simplicialJoinStdIso 0 1).hom.app (Opposite.op ⦋d⦌) t, ?_⟩
      rw [← joinStdIso_natTowerEdge_eq_spine2Simplex n]
      have hInv := ConcreteCategory.congr_hom
        (NatTrans.congr_app (simplicialJoinStdIso 0 1).hom_inv_id (Opposite.op ⦋d⦌)) t
      change towerConePosetIso.{v}.hom.app (Opposite.op ⦋d⦌)
        ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ natTowerEdge.{v} n)).app (Opposite.op ⦋d⦌)
          ((simplicialJoinStdIso 0 1).inv.app (Opposite.op ⦋d⦌)
            ((simplicialJoinStdIso 0 1).hom.app (Opposite.op ⦋d⦌) t))) =
        towerConePosetIso.{v}.hom.app (Opposite.op ⦋d⦌)
          ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ fR)).app (Opposite.op ⦋d⦌) s)
      congr 1
      exact (congrArg _ hInv).trans ht
    · rintro ⟨n, t, rfl⟩
      rw [← joinStdIso_natTowerEdge_eq_spine2Simplex n]
      have htMem : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ natTowerEdge.{v} n)).app
          (Opposite.op ⦋d⦌) ((simplicialJoinStdIso 0 1).inv.app (Opposite.op ⦋d⦌) t) ∈
          (Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ fR))).obj
            (Opposite.op ⦋d⦌) := by
        rw [hRangeMid, Subfunctor.iSup_obj, Set.mem_iUnion]
        exact ⟨n, _, rfl⟩
      obtain ⟨s, hs⟩ := htMem
      refine ⟨s, ?_⟩
      change towerConePosetIso.{v}.hom.app (Opposite.op ⦋d⦌)
        ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ fR)).app (Opposite.op ⦋d⦌) s) = _
      exact congrArg (towerConePosetIso.{v}.hom.app (Opposite.op ⦋d⦌)) hs
  have hFac : Subcomplex.toRange φ ≫ (Subcomplex.range φ).ι = φ := Subcomplex.toRange_ι φ
  have hRangeCat : SSet.categoricalEquivalences (Subcomplex.range φ).ι :=
    SSet.categoricalEquivalences.of_precomp (Subcomplex.toRange φ) (Subcomplex.range φ).ι
      (SSet.categoricalEquivalences.of_isIso _) (hFac.symm ▸ hφCat)
  exact hRange ▸ hRangeCat

private theorem nerveMap_evenConeFunctor_obj {d : ℕ} (y : (nerve TowerConePoset.{v}) _⦋d⦌)
    (k : Fin (d + 1)) :
    ((nerveMap evenConeFunctor.{v}).app (Opposite.op ⦋d⦌) y).obj k =
      evenConeFunctor.{v}.obj (y.obj k) :=
  rfl

/-- `evenSpineConeSub ↪ evenConeSub` is a categorical equivalence (isomorphic to
`spineConeSub ↪ nerve TowerConePoset` via `evenConeFunctor`). -/
private theorem categoricalEquivalences_evenSpine_to_even :
    SSet.categoricalEquivalences
      (Subcomplex.homOfLE (fun _ _ h ↦ h.1 : evenSpineConeSub.{v} ≤ evenConeSub.{v})) := by
  have hEvenMono : Mono (nerveMap evenConeFunctor.{v}) := by
    rw [NatTrans.mono_iff_mono_app]
    rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ d
    rw [mono_iff_injective]
    intro x y hxy
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hk := congrArg (fun z : ComposableArrows TowerConePoset.{v} d ↦ z.obj k) hxy
    rw [nerveMap_evenConeFunctor_obj, nerveMap_evenConeFunctor_obj] at hk
    cases hxk : x.obj k with
    | apex =>
      cases hyk : y.obj k with
      | apex => rfl
      | stage _ => rw [hxk, hyk] at hk; cases hk
    | stage m =>
      cases hyk : y.obj k with
      | apex => rw [hxk, hyk] at hk; cases hk
      | stage n =>
        rw [hxk, hyk] at hk
        dsimp only [evenConeFunctor, conePosetReindex] at hk
        have hEq := congrArg (fun z : TowerConePoset.{v} ↦ match z with
          | .apex => 0
          | .stage r => r.down) hk
        dsimp only at hEq
        exact congrArg TowerConePoset.stage (ULift.ext (by omega))
  have hRangeEven : Subcomplex.range (nerveMap evenConeFunctor.{v}) = evenConeSub.{v} := by
    ext ⟨d⟩ x
    induction d using SimplexCategory.rec with | _ d
    constructor
    · rintro ⟨y, rfl⟩ k
      rw [nerveMap_evenConeFunctor_obj]
      cases y.obj k with
      | apex => trivial
      | stage m => change (2 * m.down) % 2 = 0; omega
    · intro hx
      let yObj : Fin (d + 1) → TowerConePoset.{v} := fun k ↦ match x.obj k with
        | .apex => .apex
        | .stage m => .stage (ULift.up (m.down / 2))
      have hyMono : Monotone yObj := by
        intro i j hij
        have hle := leOfHom (x.map (homOfLE hij))
        dsimp only [yObj]
        cases hxi : x.obj i with
        | apex => trivial
        | stage mi =>
          cases hxj : x.obj j with
          | apex => rw [hxi, hxj] at hle; exact False.elim hle
          | stage mj =>
            rw [hxi, hxj] at hle; change mj.down ≤ mi.down at hle
            exact Nat.div_le_div_right hle
      refine ⟨{ obj := yObj, map f := homOfLE (X := TowerConePoset.{v}) (hyMono (leOfHom f)) }, ?_⟩
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      have hk := hx k
      rw [nerveMap_evenConeFunctor_obj]
      change evenConeFunctor.obj (yObj k) = x.obj k
      dsimp only [yObj, evenConeFunctor, conePosetReindex]
      cases hxk : x.obj k with
      | apex => rfl
      | stage m =>
        rw [hxk] at hk
        dsimp only at hk ⊢
        apply congrArg TowerConePoset.stage; apply ULift.ext
        change 2 * (m.down / 2) = m.down
        omega
  have hRangeEvenSp : Subcomplex.range (spineConeSub.{v}.ι ≫ nerveMap evenConeFunctor.{v}) =
      evenSpineConeSub.{v} := by
    ext ⟨d⟩ x
    induction d using SimplexCategory.rec with | _ d
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨fun k ↦ ?_, fun i j ↦ ?_⟩
      · change match ((nerveMap evenConeFunctor.{v}).app (Opposite.op ⦋d⦌) y.1).obj k with
          | .apex => True
          | .stage m => m.down % 2 = 0
        rw [nerveMap_evenConeFunctor_obj]
        cases y.1.obj k with
        | apex => trivial
        | stage m => change (2 * m.down) % 2 = 0; omega
      · have hij := y.2 i j
        change match ((nerveMap evenConeFunctor.{v}).app (Opposite.op ⦋d⦌) y.1).obj i,
            ((nerveMap evenConeFunctor.{v}).app (Opposite.op ⦋d⦌) y.1).obj j with
          | .stage mi, .stage mj => mi.down ≤ mj.down + 2
          | _, _ => True
        rw [nerveMap_evenConeFunctor_obj, nerveMap_evenConeFunctor_obj]
        cases hyi : y.1.obj i <;> cases hyj : y.1.obj j <;> try trivial
        rw [hyi, hyj] at hij
        change 2 * _ ≤ 2 * _ + 2; omega
    · rintro ⟨hEven, hDiff⟩
      obtain ⟨y, hy⟩ := (hRangeEven.symm ▸ hEven : x ∈ (Subcomplex.range (nerveMap evenConeFunctor.{v})).obj _)
      have hySp : y ∈ spineConeSub.{v}.obj (Opposite.op ⦋d⦌) := by
        intro i j
        have hij := hDiff i j
        rw [← hy, nerveMap_evenConeFunctor_obj, nerveMap_evenConeFunctor_obj] at hij
        cases hyi : y.obj i <;> cases hyj : y.obj j <;> try trivial
        rw [hyi, hyj] at hij
        change 2 * _ ≤ 2 * _ + 2 at hij; omega
      exact ⟨⟨y, hySp⟩, hy⟩
  let e1 : (nerve TowerConePoset.{v}) ≅ evenConeSub.{v}.toSSet :=
    asIso (Subcomplex.toRange (nerveMap evenConeFunctor.{v})) ≪≫
      subcomplexIsoOfEq hRangeEven
  let e0 : spineConeSub.{v}.toSSet ≅ evenSpineConeSub.{v}.toSSet :=
    asIso (Subcomplex.toRange (spineConeSub.{v}.ι ≫ nerveMap evenConeFunctor.{v})) ≪≫
      subcomplexIsoOfEq hRangeEvenSp
  have hSq : e0.hom ≫ Subcomplex.homOfLE (fun _ _ h ↦ h.1 : evenSpineConeSub.{v} ≤ evenConeSub.{v}) =
      spineConeSub.{v}.ι ≫ e1.hom := by
    apply (cancel_mono evenConeSub.{v}.ι).1
    rw [Category.assoc, Subcomplex.homOfLE_ι, Category.assoc]
    dsimp only [e0, e1, subcomplexIsoOfEq]
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, Subcomplex.homOfLE_ι,
      Subcomplex.homOfLE_ι, asIso_hom, asIso_hom, Subcomplex.toRange_ι, Subcomplex.toRange_ι]
  have hComp : SSet.categoricalEquivalences (spineConeSub.{v}.ι ≫ e1.hom) :=
    SSet.categoricalEquivalences.comp_mem _ _ categoricalEquivalences_spineConeSub_ι
      (SSet.categoricalEquivalences.of_isIso _)
  exact SSet.categoricalEquivalences.of_precomp e0.hom _
    (SSet.categoricalEquivalences.of_isIso _) (hSq.symm ▸ hComp)

/-- `midConeSub ↪ interleavedConeSub` is a Joyal trivial cofibration (pushout of
`evenSpineConeSub ↪ evenConeSub`). -/
private theorem categoricalEquivalences_mid_to_interleaved :
    SSet.categoricalEquivalences (Subcomplex.homOfLE midConeSub_le_interleavedConeSub.{v}) := by
  classical
  let : ModelCategory SSet.{v} := joyalModelCategory.{v}
  suffices hTriv : trivialCofibrations SSet.{v}
      (Subcomplex.homOfLE midConeSub_le_interleavedConeSub.{v}) from
    (joyalModelCategory_classes.{v}.2.1 ▸ hTriv.2)
  rw [← fibrations_llp]
  intro X Y p hpFib
  have hEvenTriv : trivialCofibrations SSet.{v}
      (Subcomplex.homOfLE (fun _ _ h ↦ h.1 : evenSpineConeSub.{v} ≤ evenConeSub.{v})) := by
    rw [trivialCofibrations, joyalModelCategory_classes.{v}.1, joyalModelCategory_classes.{v}.2.1]
    exact ⟨inferInstance, categoricalEquivalences_evenSpine_to_even⟩
  have hEvenLift : HasLiftingProperty
      (Subcomplex.homOfLE (fun _ _ h ↦ h.1 : evenSpineConeSub.{v} ≤ evenConeSub.{v})) p := by
    have hMem : (trivialCofibrations SSet.{v}).rlp p := by
      rw [trivialCofibrations_rlp]; exact hpFib
    exact hMem _ hEvenTriv
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hEvSpLeMid : evenSpineConeSub.{v} ≤ midConeSub.{v} := by
    rw [← midConeSub_inf_evenConeSub]; exact inf_le_left
  have sqEv : CommSq (Subcomplex.homOfLE hEvSpLeMid ≫ f)
      (Subcomplex.homOfLE (fun _ _ h ↦ h.1 : evenSpineConeSub.{v} ≤ evenConeSub.{v})) p
      (Subcomplex.homOfLE (le_sup_left : evenConeSub.{v} ≤ interleavedConeSub.{v}) ≫ g) := by
    refine ⟨?_⟩
    rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc]
    congr 1
  obtain ⟨lEv, hlEvLeft, hlEvRight⟩ := hEvenLift.sq_hasLift sqEv
  -- Glue `f` on `midConeSub` and `lEv` on `evenConeSub` along `midConeSub ⊓ evenConeSub = evenSpineConeSub`.
  have hMemInter {d : SimplexCategoryᵒᵖ} {x : (nerve TowerConePoset.{v}).obj d}
      (hx : x ∈ interleavedConeSub.{v}.obj d) (hNot : x ∉ midConeSub.{v}.obj d) :
      x ∈ evenConeSub.{v}.obj d := by
    rw [← midConeSub_sup_evenConeSub] at hx
    exact hx.resolve_left hNot
  let l : (interleavedConeSub.{v} : SSet.{v}) ⟶ X :=
    { app d := ↾fun x ↦
        if hx : x.1 ∈ midConeSub.{v}.obj d then f.app d ⟨x.1, hx⟩
        else lEv.app d ⟨x.1, hMemInter x.2 hx⟩
      naturality {d e} φ := by
        apply ConcreteCategory.hom_ext; intro x
        change (if hx' : (nerve TowerConePoset.{v}).map φ x.1 ∈ midConeSub.{v}.obj e then _ else _) =
          X.map φ (if hx : x.1 ∈ midConeSub.{v}.obj d then _ else _)
        by_cases hx : x.1 ∈ midConeSub.{v}.obj d
        · have hx' : (nerve TowerConePoset.{v}).map φ x.1 ∈ midConeSub.{v}.obj e :=
            midConeSub.{v}.map φ hx
          simp only [hx, hx', ↓reduceDIte]
          exact ConcreteCategory.congr_hom (f.naturality φ) ⟨x.1, hx⟩
        · simp only [hx, ↓reduceDIte]
          have hxEv := hMemInter x.2 hx
          have hxEv' : (nerve TowerConePoset.{v}).map φ x.1 ∈ evenConeSub.{v}.obj e :=
            evenConeSub.{v}.map φ hxEv
          by_cases hx' : (nerve TowerConePoset.{v}).map φ x.1 ∈ midConeSub.{v}.obj e
          · simp only [hx', ↓reduceDIte]
            have hInf : (nerve TowerConePoset.{v}).map φ x.1 ∈ evenSpineConeSub.{v}.obj e := by
              rw [← midConeSub_inf_evenConeSub]; exact ⟨hx', hxEv'⟩
            have hAg := ConcreteCategory.congr_hom (NatTrans.congr_app hlEvLeft e) ⟨_, hInf⟩
            exact hAg.symm.trans (ConcreteCategory.congr_hom (lEv.naturality φ) ⟨x.1, hxEv⟩)
          · simp only [hx', ↓reduceDIte]
            exact ConcreteCategory.congr_hom (lEv.naturality φ) ⟨x.1, hxEv⟩ }
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    change (if hx : x.1 ∈ midConeSub.{v}.obj d then _ else _) = f.app d x
    simp only [x.2, ↓reduceDIte]; rfl
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    change p.app d (if hx : x.1 ∈ midConeSub.{v}.obj d then _ else _) = g.app d x
    by_cases hx : x.1 ∈ midConeSub.{v}.obj d
    · simp only [hx, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d) ⟨x.1, hx⟩
    · simp only [hx, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hlEvRight d) ⟨x.1, hMemInter x.2 hx⟩

/-- **`interleavedConeSub.ι : interleavedConeSub ↪ nerve TowerConePoset` is a categorical
equivalence** (by 2-out-of-3 against `spineConeSub ↪ interleavedConeSub` and
`spineConeSub ↪ nerve TowerConePoset`). -/
private theorem categoricalEquivalences_interleavedConeSub_ι :
    SSet.categoricalEquivalences interleavedConeSub.{v}.ι := by
  have hSpToS : SSet.categoricalEquivalences
      (Subcomplex.homOfLE spineConeSub_le_interleavedConeSub.{v}) := by
    have hComp : Subcomplex.homOfLE (le_sup_left : spineConeSub.{v} ≤ midConeSub.{v}) ≫
        Subcomplex.homOfLE midConeSub_le_interleavedConeSub.{v} =
        Subcomplex.homOfLE spineConeSub_le_interleavedConeSub.{v} := rfl
    rw [← hComp]
    exact SSet.categoricalEquivalences.comp_mem _ _
      categoricalEquivalences_spine_to_mid categoricalEquivalences_mid_to_interleaved
  exact SSet.categoricalEquivalences.of_precomp
    (Subcomplex.homOfLE spineConeSub_le_interleavedConeSub.{v}) interleavedConeSub.{v}.ι
    hSpToS (by rw [Subcomplex.homOfLE_ι]; exact categoricalEquivalences_spineConeSub_ι)

/-- Face `d₂ : Δ[2] ⟶ Δ[3]` of the `n`-th interleaved 3-cell lands in `evenConeFunctor` on
`(.apex, .stage (n + 1), .stage n)`. -/
@[expose] def evenStep2Simplex (n : ℕ) : (Δ[2] : SSet.{v}) ⟶ nerve TowerConePoset.{v} :=
  let v : Fin 3 → TowerConePoset.{v} := fun i ↦ match i with
    | 0 => .apex
    | 1 => .stage (ULift.up (n + 1))
    | 2 => .stage (ULift.up n)
  have hv : Monotone v := by
    have hSt (a b : ℕ) (h : b ≤ a) :
        (TowerConePoset.stage (ULift.up.{v} a)) ≤ .stage (ULift.up.{v} b) := h
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [v]
    all_goals first | trivial | exact hSt _ _ (by omega)
  (stdSimplex.isoNerve 2).hom ≫ nerveMap
    { obj x := v x.down
      map h := homOfLE (X := TowerConePoset.{v}) (hv (ULift.up_le.1 (leOfHom h))) }

private theorem evenStep2Simplex_obj (n : ℕ) {d : ℕ} (s : (Δ[2] : SSet.{v}) _⦋d⦌) (k : Fin (d + 1)) :
    ((evenStep2Simplex.{v} n).app (Opposite.op ⦋d⦌) s).obj k =
      match s k with
      | 0 => .apex
      | 1 => .stage (ULift.up (n + 1))
      | 2 => .stage (ULift.up n) :=
  rfl

private theorem cellSimplex_δ2 (n : ℕ) :
    stdSimplex.δ (2 : Fin 4) ≫ cellSimplex.{v} n =
      evenStep2Simplex.{v} n ≫ nerveMap evenConeFunctor.{v} := by
  apply SSet.hom_ext; rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ d
  apply ConcreteCategory.hom_ext; intro s
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change ((cellSimplex.{v} n).app (Opposite.op ⦋d⦌) ((stdSimplex.δ (2 : Fin 4)).app _ s)).obj k =
    ((nerveMap evenConeFunctor.{v}).app (Opposite.op ⦋d⦌) ((evenStep2Simplex.{v} n).app _ s)).obj k
  rw [cellSimplex_obj, nerveMap_evenConeFunctor_obj, evenStep2Simplex_obj]
  change (match (2 : Fin 4).succAbove (s k) with
    | 0 => TowerConePoset.apex
    | 1 => .stage (ULift.up (2 * n + 2))
    | 2 => .stage (ULift.up (2 * n + 1))
    | 3 => .stage (ULift.up (2 * n))) = _
  generalize s k = j
  fin_cases j
  · rfl
  · apply congrArg TowerConePoset.stage; apply ULift.ext
    change 2 * n + 2 = 2 * (n + 1); omega
  · rfl

/-- Halving retraction `evenConeSub ⟶ nerve TowerConePoset`. -/
private def halveEven : evenConeSub.{v}.toSSet ⟶ nerve TowerConePoset.{v} where
  app d := ↾fun x ↦
    { obj k := match x.1.obj k with
        | .apex => .apex
        | .stage m => .stage (ULift.up (m.down / 2))
      map {i j} h := homOfLE (X := TowerConePoset.{v}) (by
        have hle := leOfHom (x.1.map h)
        cases hxi : x.1.obj i with
        | apex => trivial
        | stage mi =>
          cases hxj : x.1.obj j with
          | apex => rw [hxi, hxj] at hle; exact False.elim hle
          | stage mj =>
            rw [hxi, hxj] at hle; change mj.down ≤ mi.down at hle
            exact Nat.div_le_div_right hle) }
  naturality {d e} φ := by
    apply ConcreteCategory.hom_ext; intro x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem halveEven_comp_evenConeFunctor :
    Subcomplex.lift (nerveMap evenConeFunctor.{v}) (by
      rintro ⟨d⟩ _ ⟨y, rfl⟩ k
      induction d using SimplexCategory.rec with | _ d
      rw [nerveMap_evenConeFunctor_obj]
      cases y.obj k with
      | apex => trivial
      | stage m => change (2 * m.down) % 2 = 0; omega) ≫
    halveEven.{v} = 𝟙 (nerve TowerConePoset.{v}) := by
  apply SSet.hom_ext; rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ d
  apply ConcreteCategory.hom_ext; intro y
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  dsimp only [NatTrans.comp_app, types_comp_apply, halveEven]
  change (match ((nerveMap evenConeFunctor.{v}).app (Opposite.op ⦋d⦌) y).obj k with
    | .apex => TowerConePoset.apex
    | .stage m => .stage (ULift.up (m.down / 2))) = y.obj k
  rw [nerveMap_evenConeFunctor_obj]
  cases hyk : y.obj k with
  | apex => rfl
  | stage m =>
    apply congrArg TowerConePoset.stage; apply ULift.ext
    change (2 * m.down) / 2 = m.down; omega

private theorem cellSimplex_even_agree {Q : SSet.{v}}
    (qEven : nerve TowerConePoset.{v} ⟶ Q)
    (τ : ℕ → ((Δ[3] : SSet.{v}) ⟶ Q))
    (hMatch : ∀ n : ℕ, stdSimplex.δ (2 : Fin 4) ≫ τ n = evenStep2Simplex.{v} n ≫ qEven)
    (n : ℕ) {d : SimplexCategoryᵒᵖ} (s : (Δ[3] : SSet.{v}).obj d)
    (hs : (cellSimplex.{v} n).app d s ∈ evenConeSub.{v}.obj d) :
    (τ n).app d s = qEven.app d (halveEven.{v}.app d ⟨(cellSimplex.{v} n).app d s, hs⟩) := by
  obtain ⟨⟨k⟩⟩ := d
  have hNo2 : ∀ i : Fin (k + 1), s i ≠ 2 := by
    intro i hi2
    have h2 := hs i
    rw [cellSimplex_obj, hi2] at h2
    change (2 * n + 1) % 2 = 0 at h2
    omega
  let tFun : Fin (k + 1) → Fin 3 := fun i ↦ match s i with
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 2
  have htMono : Monotone tFun := by
    intro a b hab
    have hle : s a ≤ s b := (stdSimplex.objEquiv s).toOrderHom.monotone hab
    have ha := hNo2 a; have hb := hNo2 b
    dsimp only [tFun]
    split <;> split <;> simp only [*] at hle
    all_goals try exact absurd ‹_› ha
    all_goals try exact absurd ‹_› hb
    all_goals try exact absurd hle (by decide)
    all_goals decide
  let t : (Δ[2] : SSet.{v}) _⦋k⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨tFun, htMono⟩)
  have hδ2t : (stdSimplex.δ (2 : Fin 4)).app (Opposite.op ⦋k⦌) t = s := by
    apply stdSimplex.ext; intro i
    have hi := hNo2 i
    change (2 : Fin 4).succAbove (tFun i) = s i
    dsimp only [tFun]
    split
    · rename_i h; rw [h]; rfl
    · rename_i h; rw [h]; rfl
    · rename_i h; exact (hi h).elim
    · rename_i h; rw [h]; rfl
  have hMatchT := ConcreteCategory.congr_hom (NatTrans.congr_app (hMatch n) (Opposite.op ⦋k⦌)) t
  have hτEq : (τ n).app (Opposite.op ⦋k⦌) s =
      (τ n).app (Opposite.op ⦋k⦌) ((stdSimplex.δ (2 : Fin 4)).app (Opposite.op ⦋k⦌) t) :=
    congrArg ((τ n).app (Opposite.op ⦋k⦌)) hδ2t.symm
  refine hτEq.trans (hMatchT.trans ?_)
  apply congrArg (qEven.app (Opposite.op ⦋k⦌))
  change ((evenStep2Simplex.{v} n).app (Opposite.op ⦋k⦌) t) =
    halveEven.{v}.app (Opposite.op ⦋k⦌) ⟨(cellSimplex.{v} n).app (Opposite.op ⦋k⦌) s, hs⟩
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hi := hNo2 i
  rw [evenStep2Simplex_obj]
  change (match tFun i with
    | 0 => TowerConePoset.apex
    | 1 => .stage (ULift.up (n + 1))
    | 2 => .stage (ULift.up n)) =
    match ((cellSimplex.{v} n).app (Opposite.op ⦋k⦌) s).obj i with
    | .apex => TowerConePoset.apex
    | .stage m => .stage (ULift.up (m.down / 2))
  rw [cellSimplex_obj]
  have hVal : s i = 0 ∨ s i = 1 ∨ s i = 3 := by
    have hlt := (s i).isLt
    have hne : (s i).val ≠ 2 := fun h ↦ hi (Fin.ext h)
    rcases (by omega : (s i).val = 0 ∨ (s i).val = 1 ∨ (s i).val = 3) with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hVal with h0 | h1 | h3
  · simp only [tFun, h0]
  · simp only [tFun, h1]
    apply congrArg TowerConePoset.stage; apply ULift.ext
    change n + 1 = (2 * n + 2) / 2; omega
  · simp only [tFun, h3]
    apply congrArg TowerConePoset.stage; apply ULift.ext
    change n = (2 * n) / 2; omega

/-- **Universal interleaved cone extension in any quasicategory `Q`.**
Given a cone `qEven : nerve TowerConePoset ⟶ Q` on the even stages and a family of 3-simplices
`τ n : Δ[3] ⟶ Q` whose `d₂` face matches `evenStep2Simplex n ≫ qEven`, there exists an
interleaved cone `c : nerve TowerConePoset ⟶ Q` extending `qEven` on even stages
(`nerveMap evenConeFunctor ≫ c = qEven`) and `τ n` on every 3-cell (`cellSimplex n ≫ c = τ n`). -/
theorem exists_extension_of_interleavedConeSub {Q : SSet.{v}} [Q.Quasicategory]
    (qEven : nerve TowerConePoset.{v} ⟶ Q)
    (τ : ℕ → ((Δ[3] : SSet.{v}) ⟶ Q))
    (hMatch : ∀ n : ℕ, stdSimplex.δ (2 : Fin 4) ≫ τ n = evenStep2Simplex.{v} n ≫ qEven) :
    ∃ c : nerve TowerConePoset.{v} ⟶ Q,
      nerveMap evenConeFunctor.{v} ≫ c = qEven ∧
      ∀ n : ℕ, cellSimplex.{v} n ≫ c = τ n := by
  classical
  have hCellUnique {n m : ℕ} (hnm : n ≠ m) :
      cellSub.{v} n ⊓ cellSub.{v} m ≤ evenConeSub.{v} := by
    rintro ⟨d⟩ x ⟨hn, hm⟩ k
    induction d using SimplexCategory.rec with | _ d
    have h1 := (mem_cellSub_iff n x).1 hn k
    have h2 := (mem_cellSub_iff m x).1 hm k
    cases hxk : x.obj k with
    | apex => trivial
    | stage r => rw [hxk] at h1 h2; omega
  let cS : interleavedConeSub.{v}.toSSet ⟶ Q :=
    { app d := ↾fun x ↦
        if hx : x.1 ∈ evenConeSub.{v}.obj d then qEven.app d (halveEven.{v}.app d ⟨x.1, hx⟩)
        else
          have hxCell : ∃ n, x.1 ∈ (cellSub.{v} n).obj d := by
            have h := x.2.resolve_left hx; rw [Subfunctor.iSup_obj, Set.mem_iUnion] at h; exact h
          (τ hxCell.choose).app d hxCell.choose_spec.choose
      naturality {d e} φ := by
        apply ConcreteCategory.hom_ext; intro x
        change (if hx' : (nerve TowerConePoset.{v}).map φ x.1 ∈ evenConeSub.{v}.obj e then _ else _) =
          Q.map φ (if hx : x.1 ∈ evenConeSub.{v}.obj d then _ else _)
        by_cases hx : x.1 ∈ evenConeSub.{v}.obj d
        · have hx' : (nerve TowerConePoset.{v}).map φ x.1 ∈ evenConeSub.{v}.obj e :=
            evenConeSub.{v}.map φ hx
          simp only [hx, hx', ↓reduceDIte]
          exact ConcreteCategory.congr_hom ((halveEven.{v} ≫ qEven).naturality φ) ⟨x.1, hx⟩
        · simp only [hx, ↓reduceDIte]
          have hxCell : ∃ n, x.1 ∈ (cellSub.{v} n).obj d := by
            have h := x.2.resolve_left hx; rw [Subfunctor.iSup_obj, Set.mem_iUnion] at h; exact h
          set n := hxCell.choose
          set s := hxCell.choose_spec.choose
          have hs : (cellSimplex.{v} n).app d s = x.1 := hxCell.choose_spec.choose_spec
          have hMap : (cellSimplex.{v} n).app e ((Δ[3] : SSet.{v}).map φ s) =
              (nerve TowerConePoset.{v}).map φ x.1 := by
            rw [← hs]; exact (ConcreteCategory.congr_hom ((cellSimplex.{v} n).naturality φ) s).symm
          by_cases hx' : (nerve TowerConePoset.{v}).map φ x.1 ∈ evenConeSub.{v}.obj e
          · simp only [hx', ↓reduceDIte]
            have hNat := ConcreteCategory.congr_hom ((τ n).naturality φ) s
            refine Eq.trans ?_ hNat
            have hAg := cellSimplex_even_agree qEven τ hMatch n
              ((Δ[3] : SSet.{v}).map φ s) (hMap.symm ▸ hx')
            refine Eq.trans ?_ hAg.symm
            congr 1; apply congrArg (halveEven.{v}.app e); exact Subtype.ext hMap.symm
          · simp only [hx', ↓reduceDIte]
            have hxCell' : ∃ m, (nerve TowerConePoset.{v}).map φ x.1 ∈ (cellSub.{v} m).obj e :=
              ⟨n, (Δ[3] : SSet.{v}).map φ s, hMap⟩
            have hEqN : hxCell'.choose = n := by
              by_contra hne
              exact hx' (hCellUnique hne e ⟨hxCell'.choose_spec,
                ⟨(Δ[3] : SSet.{v}).map φ s, hMap⟩⟩)
            have hEqS : ∀ (m : ℕ) (hm : m = n)
                (hmMem : ∃ a, (cellSimplex.{v} m).app e a = (nerve TowerConePoset.{v}).map φ x.1),
                (τ m).app e hmMem.choose = (τ n).app e ((Δ[3] : SSet.{v}).map φ s) := by
              intro m hm hmMem
              subst hm
              have hInj := (mono_iff_injective ((cellSimplex.{v} n).app e)).1
                ((NatTrans.mono_iff_mono_app (cellSimplex.{v} n)).1 (mono_cellSimplex n) e)
              rw [hInj (hmMem.choose_spec.trans hMap.symm)]
            rw [hEqS hxCell'.choose hEqN hxCell'.choose_spec]
            exact ConcreteCategory.congr_hom ((τ n).naturality φ) s }
  -- Step 4: Extend `cS` along the Joyal trivial cofibration `interleavedConeSub.ι` into `Q`.
  let : ModelCategory SSet.{v} := joyalModelCategory.{v}
  have hTriv : trivialCofibrations SSet.{v} interleavedConeSub.{v}.ι := by
    rw [trivialCofibrations, joyalModelCategory_classes.{v}.1, joyalModelCategory_classes.{v}.2.1]
    exact ⟨inferInstance, categoricalEquivalences_interleavedConeSub_ι⟩
  have hQFib : Fibration (terminal.from Q) :=
    (fibration_iff _).2 (joyalModelCategory_classes.{v}.2.2 ▸
      (SSet.quasicategory_iff_categoricalFibrations_terminal_from Q).1 inferInstance)
  have hLift : HasLiftingProperty interleavedConeSub.{v}.ι (terminal.from Q) := by
    have hMem : (trivialCofibrations SSet.{v}).rlp (terminal.from Q) := by
      rw [trivialCofibrations_rlp]; exact mem_fibrations _
    exact hMem _ hTriv
  have sq : CommSq cS interleavedConeSub.{v}.ι (terminal.from Q)
      (terminal.from (nerve TowerConePoset.{v})) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨c, hcExt, -⟩ := hLift.sq_hasLift sq
  refine ⟨c, ?_, fun n ↦ ?_⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
    obtain ⟨⟨m⟩⟩ := d
    have hyEv : (nerveMap evenConeFunctor.{v}).app (Opposite.op ⦋m⦌) y ∈
        evenConeSub.{v}.obj (Opposite.op ⦋m⦌) := by
      intro k
      rw [nerveMap_evenConeFunctor_obj]
      cases y.obj k with
      | apex => trivial
      | stage r => change (2 * r.down) % 2 = 0; omega
    have hExt := ConcreteCategory.congr_hom (NatTrans.congr_app hcExt (Opposite.op ⦋m⦌))
      ⟨(nerveMap evenConeFunctor.{v}).app (Opposite.op ⦋m⦌) y, Or.inl hyEv⟩
    change c.app (Opposite.op ⦋m⦌) ((nerveMap evenConeFunctor.{v}).app (Opposite.op ⦋m⦌) y) = _
    refine hExt.trans ?_
    change (if hx : _ then _ else _) = _
    simp only [hyEv, ↓reduceDIte]
    exact congrArg (qEven.app (Opposite.op ⦋m⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app halveEven_comp_evenConeFunctor (Opposite.op ⦋m⦌)) y)
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
    have hsMem : (cellSimplex.{v} n).app d s ∈ interleavedConeSub.{v}.obj d :=
      Or.inr (by rw [Subfunctor.iSup_obj, Set.mem_iUnion]; exact ⟨n, ⟨s, rfl⟩⟩)
    have hExt := ConcreteCategory.congr_hom (NatTrans.congr_app hcExt d)
      ⟨(cellSimplex.{v} n).app d s, hsMem⟩
    change c.app d ((cellSimplex.{v} n).app d s) = _
    refine hExt.trans ?_
    change (if hx : _ then _ else _) = _
    by_cases hx : (cellSimplex.{v} n).app d s ∈ evenConeSub.{v}.obj d
    · simp only [hx, ↓reduceDIte]
      exact (cellSimplex_even_agree qEven τ hMatch n s hx).symm
    · simp only [hx, ↓reduceDIte]
      have hxCell : ∃ m, (cellSimplex.{v} n).app d s ∈ (cellSub.{v} m).obj d := ⟨n, s, rfl⟩
      have hEqN : hxCell.choose = n := by
        by_contra hne
        exact hx (hCellUnique hne d ⟨hxCell.choose_spec, ⟨s, rfl⟩⟩)
      have hEqS : ∀ (m : ℕ) (hm : m = n) (hmMem : (cellSimplex.{v} n).app d s ∈ (cellSub.{v} m).obj d),
          (τ m).app d hmMem.choose = (τ n).app d s := by
        intro m hm hmMem
        subst hm
        have hInj := (mono_iff_injective ((cellSimplex.{v} m).app d)).1
          ((NatTrans.mono_iff_mono_app (cellSimplex.{v} m)).1 (mono_cellSimplex m) d)
        rw [hInj hmMem.choose_spec]
      exact hEqS hxCell.choose hEqN hxCell.choose_spec

/-- The cone leg `apex → stage n` of `oddConeFunctor` agrees with `d₁ ∘ d₃ ∘ cellSimplex n`. -/
private theorem oddCone_rawEdge_eq_cellSimplex (n : ℕ) :
    ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage.{v} n)))) ≫
      nerveLeftCone towerConeInPoset.{v} ≫ nerveMap oddConeFunctor.{v} =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ cellSimplex.{v} n := by
  let k : (nerve NatTower.{v}) _⦋0⦌ := nerveEquiv.symm (towerStage n)
  let rawEdge : (Δ[1] : SSet.{v}) ⟶ simplicialLeftCone (nerve NatTower.{v}) :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ SSet.yonedaEquiv.symm k)
  apply SSet.yonedaEquiv.injective
  refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases t
  · have hInl0 : SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ := by
      ext i; fin_cases i; rfl
    have hSrcEdge : stdSimplex.δ (1 : Fin 2) ≫ rawEdge =
        simplicialLeftConePoint.app (nerve NatTower.{v}) := by
      dsimp only [rawEdge]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] := by
        rw [Iso.comp_inv_eq]
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
        rw [hInl0]; exact (simplicialJoinStdIso_inl 0 0).symm
      rw [← Category.assoc, h0]
      exact (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
        (𝟙 (Δ[0] : SSet.{v})) (SSet.yonedaEquiv.symm k)).trans (by rw [Category.id_comp]; rfl)
    have hApp0 : (SSet.yonedaEquiv (rawEdge ≫ nerveLeftCone towerConeInPoset.{v} ≫
          nerveMap oddConeFunctor.{v})).obj 0 =
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rawEdge ≫
          nerveLeftCone towerConeInPoset.{v} ≫ nerveMap oddConeFunctor.{v})).obj 0 := by
      rw [← delta_yonedaEquiv]; rfl
    change (SSet.yonedaEquiv (rawEdge ≫ nerveLeftCone towerConeInPoset.{v} ≫
      nerveMap oddConeFunctor.{v})).obj 0 = _
    rw [hApp0, ← Category.assoc, hSrcEdge, ← Category.assoc,
      simplicialLeftConePoint_nerveLeftCone]; rfl
  · have hInr0 : SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ := by
      ext i; fin_cases i; rfl
    have hTgtEdge : stdSimplex.δ (0 : Fin 2) ≫ rawEdge =
        SSet.yonedaEquiv.symm k ≫ simplicialLeftConeDiagram.app (nerve NatTower.{v}) := by
      dsimp only [rawEdge]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
        rw [Iso.comp_inv_eq]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = _
        rw [hInr0]; exact (simplicialJoinStdIso_inr 0 0).symm
      rw [← Category.assoc, h0]
      exact LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
        (𝟙 (Δ[0] : SSet.{v})) (SSet.yonedaEquiv.symm k)
    have hApp1 : (SSet.yonedaEquiv (rawEdge ≫ nerveLeftCone towerConeInPoset.{v} ≫
          nerveMap oddConeFunctor.{v})).obj 1 =
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ rawEdge ≫
          nerveLeftCone towerConeInPoset.{v} ≫ nerveMap oddConeFunctor.{v})).obj 0 := by
      rw [← delta_yonedaEquiv]; rfl
    change (SSet.yonedaEquiv (rawEdge ≫ nerveLeftCone towerConeInPoset.{v} ≫
      nerveMap oddConeFunctor.{v})).obj 1 = _
    rw [hApp1, ← Category.assoc, hTgtEdge, Category.assoc, ← Category.assoc _ (nerveLeftCone _),
      simplicialLeftConeDiagram_nerveLeftCone, ← Category.assoc, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl

/-- The 2-simplex `(2n + 3, 2n + 2, 2n + 1)` in `nerve TowerConePoset.{v}`. -/
private def oddStep2Simplex (n : ℕ) : (Δ[2] : SSet.{v}) ⟶ nerve TowerConePoset.{v} :=
  let v : Fin 3 → TowerConePoset.{v} := fun i ↦ match i with
    | 0 => .stage (ULift.up (2 * n + 3))
    | 1 => .stage (ULift.up (2 * n + 2))
    | 2 => .stage (ULift.up (2 * n + 1))
  have hv : Monotone v := by
    have hSt (a b : ℕ) (h : b ≤ a) :
        (TowerConePoset.stage (ULift.up.{v} a)) ≤ .stage (ULift.up.{v} b) := h
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [v]
    all_goals try exact hSt _ _ (by omega)
    all_goals exact absurd hij (by decide)
  (stdSimplex.isoNerve 2).hom ≫ nerveMap
    { obj x := v x.down
      map h := homOfLE (X := TowerConePoset.{v}) (hv (ULift.up_le.1 (leOfHom h))) }

private theorem oddStep2Simplex_obj (n : ℕ) {d : ℕ} (s : (Δ[2] : SSet.{v}) _⦋d⦌) (k : Fin (d + 1)) :
    ((oddStep2Simplex.{v} n).app (Opposite.op ⦋d⦌) s).obj k =
      match s k with
      | 0 => .stage (ULift.up (2 * n + 3))
      | 1 => .stage (ULift.up (2 * n + 2))
      | 2 => .stage (ULift.up (2 * n + 1)) :=
  rfl

private theorem oddStep2Simplex_δ2 (n : ℕ) :
    stdSimplex.δ (2 : Fin 3) ≫ oddStep2Simplex.{v} n =
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ cellSimplex.{v} (n + 1) := by
  apply SSet.yonedaEquiv.injective
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change ((oddStep2Simplex.{v} n).app _ ((stdSimplex.δ (2 : Fin 3)).app _ _)).obj i =
    ((cellSimplex.{v} (n + 1)).app _ ((stdSimplex.δ (0 : Fin 4)).app _
      ((stdSimplex.δ (0 : Fin 3)).app _ _))).obj i
  rw [oddStep2Simplex_obj, cellSimplex_obj]
  fin_cases i
  · apply congrArg TowerConePoset.stage; apply ULift.ext
    change 2 * n + 3 = 2 * (n + 1) + 1; omega
  · apply congrArg TowerConePoset.stage; apply ULift.ext
    change 2 * n + 2 = 2 * (n + 1); omega

private theorem oddStep2Simplex_δ0 (n : ℕ) :
    stdSimplex.δ (0 : Fin 3) ≫ oddStep2Simplex.{v} n =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ cellSimplex.{v} n := by
  apply SSet.yonedaEquiv.injective
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change ((oddStep2Simplex.{v} n).app _ ((stdSimplex.δ (0 : Fin 3)).app _ _)).obj i =
    ((cellSimplex.{v} n).app _ ((stdSimplex.δ (0 : Fin 4)).app _
      ((stdSimplex.δ (2 : Fin 3)).app _ _))).obj i
  rw [oddStep2Simplex_obj, cellSimplex_obj]
  fin_cases i <;> rfl

private theorem oddStep2Simplex_δ1 (n : ℕ) :
    stdSimplex.δ (1 : Fin 3) ≫ oddStep2Simplex.{v} n =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (natTowerStep n)) ≫
        simplicialLeftConeDiagram.app (nerve NatTower.{v}) ≫
        nerveLeftCone towerConeInPoset.{v} ≫ nerveMap oddConeFunctor.{v} := by
  let e1 : (Δ[1] : SSet.{v}) ⟶ nerve NatTower.{v} :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (natTowerStep n))
  have hRhs : e1 ≫ simplicialLeftConeDiagram.app (nerve NatTower.{v}) ≫
      nerveLeftCone towerConeInPoset.{v} ≫ nerveMap oddConeFunctor.{v} =
      e1 ≫ nerveMap towerConeIncl.{v} ≫ nerveMap oddConeFunctor.{v} := by
    rw [← Category.assoc (simplicialLeftConeDiagram.app _),
      simplicialLeftConeDiagram_nerveLeftCone]
  change stdSimplex.δ (1 : Fin 3) ≫ oddStep2Simplex.{v} n =
    e1 ≫ simplicialLeftConeDiagram.app (nerve NatTower.{v}) ≫
      nerveLeftCone towerConeInPoset.{v} ≫ nerveMap oddConeFunctor.{v}
  rw [hRhs]
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  dsimp only [e1]; rw [Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change ((oddStep2Simplex.{v} n).app _ ((stdSimplex.δ (1 : Fin 3)).app _ _)).obj i = _
  rw [oddStep2Simplex_obj]
  fin_cases i
  · apply congrArg TowerConePoset.stage; apply ULift.ext
    change 2 * n + 3 = 2 * (n + 1) + 1; omega
  · rfl

end InterleavedConeExtension

/-! ### Section 4: Unconditional open-interior exhaustion descent in `LTop` and `Cat̂∞` -/

section ExhaustionLTopDescent

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- Every `sheafPullback p` is an `LTop`-morphism. -/
theorem isLTopMorphism_sheafPullback {V Y : Type (u + 1)} [TopologicalSpace V]
    [TopologicalSpace Y] [Small.{u} V] [Small.{u} Y] (p : C(V, Y)) :
    IsLTopMorphism.{u} (sheafPullback p) :=
  ⟨fun {_} _ q hq ↦ (sheafPullback_isLeftAdjoint p).isColimitDiagram_comp q hq,
    (isLeftExact_iff_preservesFiniteLimits
      (isInfinityTopos_sheavesOfSpace Y).exists_finiteLimitDiagram (sheafPullback p)).1
      (isLeftExact_sheafPullback p)⟩

/-- Lift a 2-simplex `τ : Δ[2] ⟶ largeCatInfinity.{u}` into `LTop.{u}` when its three edges are
`LTop`-morphisms between ∞-topoi. -/
private theorem exists_twoSimplex_LTop_of_areHomotopic
    {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    (h₀ : IsInfinityTopos.{u, u + 1} C₀.1) (h₁ : IsInfinityTopos.{u, u + 1} C₁.1)
    (h₂ : IsInfinityTopos.{u, u + 1} C₂.1)
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (hf : IsLTopMorphism.{u} f) (hg : IsLTopMorphism.{u} g) (hh : IsLTopMorphism.{u} h)
    (H : AreHomotopic h (f ≫ g)) :
    ∃ τ : (Δ[2] : SSet.{u + 2}) ⟶ LTop.{u},
      stdSimplex.δ (2 : Fin 3) ≫ τ ≫ LTop.{u}.ι = ((catInfinity.edgeEquiv.{u + 1} C₀ C₁).symm f).val ∧
      stdSimplex.δ (0 : Fin 3) ≫ τ ≫ LTop.{u}.ι = ((catInfinity.edgeEquiv.{u + 1} C₁ C₂).symm g).val ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ ≫ LTop.{u}.ι = ((catInfinity.edgeEquiv.{u + 1} C₀ C₂).symm h).val := by
  obtain ⟨τ₀, h2, h0, h1⟩ := exists_twoSimplex_of_areHomotopic H
  have hRange : Subcomplex.range τ₀ ≤ LTop.{u} := by
    have hEdgeMem : ∀ α : ⦋1⦌ ⟶ ⦋2⦌,
        (largeCatInfinity.{u}).map α.op (SSet.yonedaEquiv τ₀) ∈ LTop.{u}.obj (Opposite.op ⦋1⦌) := by
      intro α
      let i0 := α.toOrderHom 0
      let i1 := α.toOrderHom 1
      have hle : i0 ≤ i1 := α.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
      have hEdgeCheck : ∀ (A B : SmallQuasicategory.{u + 1}) (k : A.1 ⟶ B.1),
          IsInfinityTopos.{u, u + 1} A.1 → IsInfinityTopos.{u, u + 1} B.1 →
          IsLTopMorphism.{u} k →
          SSet.yonedaEquiv ((catInfinity.edgeEquiv.{u + 1} A B).symm k).val ∈
            LTop.{u}.obj (Opposite.op ⦋1⦌) := by
        intro A B k hA hB hk
        rw [mem_LTop_edge_iff]
        have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
            (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val)) = A := by
          rw [delta_yonedaEquiv]; exact ((catInfinity.edgeEquiv A B).symm k).property.1
        have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
            (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val)) = B := by
          rw [delta_yonedaEquiv]; exact ((catInfinity.edgeEquiv A B).symm k).property.2
        refine ⟨hSrc.symm ▸ hA, hTgt.symm ▸ hB, ?_⟩
        have hFun : catInfinityOneSimplexFunctor
            (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val) =
            eqToHom (congrArg Subtype.val hSrc) ≫ k ≫ eqToHom (congrArg Subtype.val hTgt.symm) := by
          have hEq := catInfinity_edgeEquiv_symm_eqToHom (C₀' := A) (C₁' := B) rfl rfl
            (SSet.yonedaEquiv ((catInfinity.edgeEquiv A B).symm k).val) hSrc hTgt
          have hAp := congrArg (catInfinity.edgeEquiv A B)
            (Subtype.ext (hEq.trans (Equiv.symm_apply_apply _ _)) :
              (catInfinity.edgeEquiv A B).symm _ = (catInfinity.edgeEquiv A B).symm k)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hAp
          have hC := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrc) ≫ m ≫
            eqToHom (congrArg Subtype.val hTgt.symm)) hAp
          simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, Category.comp_id] using hC
        rw [hFun]
        exact isLTopMorphism_of_eqToHom_both (congrArg Subtype.val hSrc)
          (congrArg Subtype.val hTgt.symm) hk
      have hDegen : ∀ (A : SmallQuasicategory.{u + 1}), IsInfinityTopos.{u, u + 1} A.1 →
          (largeCatInfinity.{u}).σ (0 : Fin 1) (catInfinity.vertexEquiv.symm A) ∈
            LTop.{u}.obj (Opposite.op ⦋1⦌) := by
        intro A hA
        have hv : catInfinity.vertexEquiv.symm A ∈ LTop.{u}.obj (Opposite.op ⦋0⦌) := by
          rw [mem_LTop_vertex_iff, Equiv.apply_symm_apply]; exact hA
        exact LTop.{u}.map (SimplexCategory.σ (0 : Fin 1)).op hv
      have hMapEq : (largeCatInfinity.{u}).map α.op (SSet.yonedaEquiv τ₀) =
          SSet.yonedaEquiv (stdSimplex.map α ≫ τ₀) :=
        SSet.yonedaEquiv_naturality α τ₀
      rw [hMapEq]
      generalize hi0 : α.toOrderHom 0 = i0
      generalize hi1 : α.toOrderHom 1 = i1
      have hle' : i0 ≤ i1 := hi0 ▸ hi1 ▸ α.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
      fin_cases i0 <;> fin_cases i1
      · have hα : α = SimplexCategory.σ 0 ≫ SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
          ext t; fin_cases t
          · exact congrArg Fin.val hi0
          · exact congrArg Fin.val hi1
        have hSrc : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2) ≫
              SimplexCategory.δ (2 : Fin 3)) ≫ τ₀) =
            catInfinity.vertexEquiv.symm C₀ := by
          rw [stdSimplex.map_comp, Category.assoc]
          change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ τ₀) = _
          rw [h2]; apply catInfinity.vertexEquiv.injective; rw [Equiv.apply_symm_apply]
          exact ((catInfinity.edgeEquiv C₀ C₁).symm f).property.1
        rw [hα, stdSimplex.map_comp, Category.assoc, ← SSet.yonedaEquiv_naturality, hSrc]
        exact hDegen C₀ h₀
      · have hα : α = SimplexCategory.δ (2 : Fin 3) := by
          ext t; fin_cases t
          · exact congrArg Fin.val hi0
          · exact congrArg Fin.val hi1
        rw [hα]; change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ₀) ∈ _; rw [h2]
        exact hEdgeCheck C₀ C₁ f h₀ h₁ hf
      · have hα : α = SimplexCategory.δ (1 : Fin 3) := by
          ext t; fin_cases t
          · exact congrArg Fin.val hi0
          · exact congrArg Fin.val hi1
        rw [hα]; change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ₀) ∈ _; rw [h1]
        exact hEdgeCheck C₀ C₂ h h₀ h₂ hh
      · exfalso; exact absurd hle' (by decide)
      · have hα : α = SimplexCategory.σ 0 ≫ SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
          ext t; fin_cases t
          · exact congrArg Fin.val hi0
          · exact congrArg Fin.val hi1
        have hMid : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2) ≫
              SimplexCategory.δ (0 : Fin 3)) ≫ τ₀) =
            catInfinity.vertexEquiv.symm C₁ := by
          rw [stdSimplex.map_comp, Category.assoc]
          change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ τ₀) = _
          rw [h0]; apply catInfinity.vertexEquiv.injective; rw [Equiv.apply_symm_apply]
          exact ((catInfinity.edgeEquiv C₁ C₂).symm g).property.1
        rw [hα, stdSimplex.map_comp, Category.assoc, ← SSet.yonedaEquiv_naturality, hMid]
        exact hDegen C₁ h₁
      · have hα : α = SimplexCategory.δ (0 : Fin 3) := by
          ext t; fin_cases t
          · exact congrArg Fin.val hi0
          · exact congrArg Fin.val hi1
        rw [hα]; change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ₀) ∈ _; rw [h0]
        exact hEdgeCheck C₁ C₂ g h₁ h₂ hg
      · exfalso; exact absurd hle' (by decide)
      · exfalso; exact absurd hle' (by decide)
      · have hα : α = SimplexCategory.σ 0 ≫ SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
          ext t; fin_cases t
          · exact congrArg Fin.val hi0
          · exact congrArg Fin.val hi1
        have hEnd : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫
              SimplexCategory.δ (0 : Fin 3)) ≫ τ₀) =
            catInfinity.vertexEquiv.symm C₂ := by
          rw [stdSimplex.map_comp, Category.assoc]
          change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ τ₀) = _
          rw [h0]; apply catInfinity.vertexEquiv.injective; rw [Equiv.apply_symm_apply]
          exact ((catInfinity.edgeEquiv C₁ C₂).symm g).property.2
        rw [hα, stdSimplex.map_comp, Category.assoc, ← SSet.yonedaEquiv_naturality, hEnd]
        exact hDegen C₂ h₂
    have hTopMem : SSet.yonedaEquiv τ₀ ∈ LTop.{u}.obj (Opposite.op ⦋2⦌) := by
      refine isVertexEdgeDetermined_LTop.{u} (SSet.yonedaEquiv τ₀) ?_ hEdgeMem
      intro i
      let α : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ i
      have hα := hEdgeMem α
      have hVert := Set.mem_preimage.1 (LTop.{u}.map (SimplexCategory.δ (0 : Fin 2)).op hα)
      rw [← Functor.map_comp_apply, ← op_comp] at hVert
      have hComp : SimplexCategory.δ (0 : Fin 2) ≫ α = SimplexCategory.const ⦋0⦌ ⦋2⦌ i := by
        ext t; fin_cases t; rfl
      rw [hComp] at hVert
      exact hVert
    rintro ⟨d⟩ _ ⟨s, rfl⟩
    induction d using SimplexCategory.rec with | _ d
    have hsEq : τ₀.app (Opposite.op ⦋d⦌) s =
        (largeCatInfinity.{u}).map (SSet.stdSimplex.objEquiv s).op (SSet.yonedaEquiv τ₀) := by
      have hNat := ConcreteCategory.congr_hom (τ₀.naturality (SSet.stdSimplex.objEquiv s).op)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
      have hS : (Δ[2] : SSet.{u + 2}).map (SSet.stdSimplex.objEquiv s).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = s := by
        apply stdSimplex.ext; intro i; rfl
      dsimp only [NatTrans.comp_app, types_comp_apply] at hNat
      rw [hS] at hNat
      exact hNat
    rw [hsEq]
    exact LTop.{u}.map _ hTopMem
  refine ⟨Subcomplex.lift τ₀ hRange, ?_, ?_, ?_⟩
  · rw [Subcomplex.lift_ι]; exact h2
  · rw [Subcomplex.lift_ι]; exact h0
  · rw [Subcomplex.lift_ι]; exact h1

/-- Assemble a `Λ[3, 1]` horn `Λ[3, 1] ⟶ Q` from three compatible 2-simplices `(f0, f2, f3)`. -/
private def mkHorn31 {Q : SSet.{v}} (f0 f2 f3 : (Δ[2] : SSet.{v}) ⟶ Q)
    (h02 : stdSimplex.δ (1 : Fin 3) ≫ f0 = stdSimplex.δ (0 : Fin 3) ≫ f2)
    (h03 : stdSimplex.δ (2 : Fin 3) ≫ f0 = stdSimplex.δ (0 : Fin 3) ≫ f3)
    (h23 : stdSimplex.δ (2 : Fin 3) ≫ f2 = stdSimplex.δ (2 : Fin 3) ≫ f3) :
    (Λ[3, 1] : SSet.{v}) ⟶ Q :=
  horn.IsCompatible.desc (n := 2) (i := 1)
    (f := fun j _ ↦
      if j = 0 then f0
      else if j = 2 then f2
      else f3)
    (by
      rw [horn.isCompatible_iff]
      intro j₁ j₂ hj₁ hj₂ hlt
      fin_cases j₁ <;> fin_cases j₂
      · exfalso; exact lt_irrefl _ hlt
      · exact (hj₂ rfl).elim
      · exact h02
      · exact h03
      · exact (hj₁ rfl).elim
      · exact (hj₁ rfl).elim
      · exact (hj₁ rfl).elim
      · exact (hj₁ rfl).elim
      · exfalso; exact absurd hlt (by decide)
      · exact (hj₂ rfl).elim
      · exfalso; exact lt_irrefl _ hlt
      · exact h23
      · exfalso; exact absurd hlt (by decide)
      · exact (hj₂ rfl).elim
      · exfalso; exact absurd hlt (by decide)
      · exfalso; exact lt_irrefl _ hlt)

/-- Identify face `d₀` of `evenStep2Simplex n ≫ qEven` with the open step restriction `rUU n`. -/
private theorem openCover_evenStep2_δ0 {U : ℕ → Opens X} (hU : Monotone U)
    {qEven : nerve TowerConePoset.{u + 2} ⟶ LTop.{u}}
    (hqEvenι : qEven ≫ LTop.{u}.ι =
      nerveMap (strictTowerPosetFunctor (openCoverSheafTower U hU spaces.{u})
        (fun n ↦ fullSubcategory_quasicategory (sheafObjects (U n) spaces.{u}))
        (openCoverSheafCone U hU spaces.{u})
        (fullSubcategory_quasicategory (sheafObjects X spaces.{u}))) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
    (n : ℕ) :
    stdSimplex.δ (0 : Fin 3) ≫ (evenStep2Simplex.{u + 2} n ≫ qEven) ≫ LTop.{u}.ι =
      ((catInfinity.edgeEquiv
        ⟨(sheavesOfSpace (U (n + 1)) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
        ⟨(sheavesOfSpace (U n) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩).symm
        (sheafOpenRestriction (isOpenEmbedding_openStepInclusion hU (Nat.le_succ n)) spaces.{u})).val := by
  let FOpen := strictTowerPosetFunctor (openCoverSheafTower U hU spaces.{u})
    (fun k ↦ fullSubcategory_quasicategory (sheafObjects (U k) spaces.{u}))
    (openCoverSheafCone U hU spaces.{u})
    (fullSubcategory_quasicategory (sheafObjects X spaces.{u}))
  rw [Category.assoc, hqEvenι, ← Category.assoc, ← Category.assoc]
  apply SSet.yonedaEquiv.injective
  let a : TowerConePoset.{u + 2} := .stage (ULift.up (n + 1))
  let b : TowerConePoset.{u + 2} := .stage (ULift.up n)
  let e : a ⟶ b := homOfLE (X := TowerConePoset.{u + 2}) (Nat.le_succ n)
  have hArr : stdSimplex.δ (0 : Fin 3) ≫ evenStep2Simplex.{u + 2} n =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ e) := by
    apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    change ((evenStep2Simplex.{u + 2} n).app (Opposite.op ⦋1⦌)
      ((stdSimplex.δ (0 : Fin 3)).app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])))).obj i = _
    rw [evenStep2Simplex_obj]
    fin_cases i <;> rfl
  rw [hArr, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ordinaryToSimplicialNerve_catInfinity_edge FOpen e
    (sheafOpenRestriction (isOpenEmbedding_openStepInclusion hU (Nat.le_succ n)) spaces.{u}) rfl

/-- Identify face `d₂` of `evenStep2Simplex n ≫ qEven` with the open restriction `rUX (n + 1)`. -/
private theorem openCover_evenStep2_δ2 {U : ℕ → Opens X} (hU : Monotone U)
    {qEven : nerve TowerConePoset.{u + 2} ⟶ LTop.{u}}
    (hqEvenι : qEven ≫ LTop.{u}.ι =
      nerveMap (strictTowerPosetFunctor (openCoverSheafTower U hU spaces.{u})
        (fun n ↦ fullSubcategory_quasicategory (sheafObjects (U n) spaces.{u}))
        (openCoverSheafCone U hU spaces.{u})
        (fullSubcategory_quasicategory (sheafObjects X spaces.{u}))) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
    (n : ℕ) :
    stdSimplex.δ (2 : Fin 3) ≫ (evenStep2Simplex.{u + 2} n ≫ qEven) ≫ LTop.{u}.ι =
      ((catInfinity.edgeEquiv
        ⟨(sheavesOfSpace X spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
        ⟨(sheavesOfSpace (U (n + 1)) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩).symm
        (sheafOpenRestriction (isOpenEmbedding_openInclusion (U (n + 1))) spaces.{u})).val := by
  let FOpen := strictTowerPosetFunctor (openCoverSheafTower U hU spaces.{u})
    (fun k ↦ fullSubcategory_quasicategory (sheafObjects (U k) spaces.{u}))
    (openCoverSheafCone U hU spaces.{u})
    (fullSubcategory_quasicategory (sheafObjects X spaces.{u}))
  rw [Category.assoc, hqEvenι, ← Category.assoc, ← Category.assoc]
  apply SSet.yonedaEquiv.injective
  let a : TowerConePoset.{u + 2} := .apex
  let b : TowerConePoset.{u + 2} := .stage (ULift.up (n + 1))
  let e : a ⟶ b := homOfLE (X := TowerConePoset.{u + 2}) trivial
  have hArr : stdSimplex.δ (2 : Fin 3) ≫ evenStep2Simplex.{u + 2} n =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ e) := by
    apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    change ((evenStep2Simplex.{u + 2} n).app (Opposite.op ⦋1⦌)
      ((stdSimplex.δ (2 : Fin 3)).app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])))).obj i = _
    rw [evenStep2Simplex_obj]
    fin_cases i <;> rfl
  rw [hArr, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ordinaryToSimplicialNerve_catInfinity_edge FOpen e
    (sheafOpenRestriction (isOpenEmbedding_openInclusion (U (n + 1))) spaces.{u}) rfl

/-- Extract a functor `g` from a 2-simplex `tri : Δ[2] ⟶ largeCatInfinity.{u}` whose `d₂` and
`d₀` faces are `f₁` and `f₂`, proving `g` represents `d₁ tri` and is homotopic to `f₁ ≫ f₂`. -/
private theorem exists_edge_homotopic_comp_of_twoSimplex
    {C₀ C₁ C₂ : SmallQuasicategory.{u + 1}}
    (f₁ : C₀.1 ⟶ C₁.1) (f₂ : C₁.1 ⟶ C₂.1)
    (tri : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (h2 : stdSimplex.δ (2 : Fin 3) ≫ tri = ((catInfinity.edgeEquiv C₀ C₁).symm f₁).val)
    (h0 : stdSimplex.δ (0 : Fin 3) ≫ tri = ((catInfinity.edgeEquiv C₁ C₂).symm f₂).val)
    (e : largeCatInfinity.{u} _⦋1⦌)
    (h1 : stdSimplex.δ (1 : Fin 3) ≫ tri = SSet.yonedaEquiv.symm e) :
    ∃ g : C₀.1 ⟶ C₂.1,
      e = SSet.yonedaEquiv ((catInfinity.edgeEquiv C₀ C₂).symm g).val ∧
      AreHomotopic g (f₁ ≫ f₂) := by
  let : C₀.1.Quasicategory := C₀.2
  let : C₁.1.Quasicategory := C₁.2
  let : C₂.1.Quasicategory := C₂.2
  have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e) = C₀ := by
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ tri =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ tri := by
      rw [← Category.assoc, ← Category.assoc]; congr 1
      exact congrArg stdSimplex.map (SimplexCategory.δ_comp_δ (i := 1) (j := 1) le_rfl).symm
    rw [h1, h2] at hδ
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e, delta_yonedaEquiv, hδ]
    exact ((catInfinity.edgeEquiv C₀ C₁).symm f₁).property.1
  have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e) = C₂ := by
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ tri =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ tri := by
      rw [← Category.assoc, ← Category.assoc]; congr 1
    rw [h1, h0] at hδ
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e, delta_yonedaEquiv, hδ]
    exact ((catInfinity.edgeEquiv C₁ C₂).symm f₂).property.2
  let g : C₀.1 ⟶ C₂.1 :=
    eqToHom (congrArg Subtype.val hSrc.symm) ≫
      catInfinityOneSimplexFunctor e ≫
      eqToHom (congrArg Subtype.val hTgt)
  have h1' : stdSimplex.δ (1 : Fin 3) ≫ tri = ((catInfinity.edgeEquiv C₀ C₂).symm g).val := by
    rw [h1]
    exact (catInfinity_edgeEquiv_symm_eqToHom (C₀' := C₀) (C₁' := C₂) rfl rfl e hSrc hTgt).symm
  have hEdge := catInfinity.twoSimplexEquiv.{u + 1} ((boundary 2).ι ≫ tri)
    (by rw [← Category.assoc, boundary.ι_ι]; exact h2)
    (by rw [← Category.assoc, boundary.ι_ι]; exact h0)
    (by rw [← Category.assoc, boundary.ι_ι]; exact h1') ⟨tri, rfl⟩
  refine ⟨g, ?_, areHomotopic_of_homEdge hEdge⟩
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, ← h1, h1']

private theorem isCofinal_op_nerveMap_op (F : ULift.{v} ℕ ⥤ ULift.{v} ℕ)
    (hF : IsCofinal (nerveMap F)) :
    IsCofinal (SSet.opFunctor.map (nerveMap F.op)) := by
  let eOp : SSet.opFunctor.obj (nerve (ULift.{v} ℕ)ᵒᵖ) ≅ nerve (ULift.{v} ℕ) :=
    SSet.opFunctor.mapIso (nerveOpIso (ULift.{v} ℕ)) ≪≫
      SSet.opFunctorCompOpFunctorIso.app (nerve (ULift.{v} ℕ))
  have hNat : SSet.opFunctor.map (nerveMap F.op) ≫ eOp.hom = eOp.hom ≫ nerveMap F := by
    dsimp only [eOp]
    rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp,
      nerveMap_op_comp_nerveOpIso_hom, Functor.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) (SSet.opFunctorCompOpFunctorIso.hom.naturality (nerveMap F))
  have hIso : SSet.opFunctor.map (nerveMap F.op) = eOp.hom ≫ nerveMap F ≫ eOp.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]; exact hNat
  rw [hIso]
  exact (isCofinal_of_isIso _).comp (hF.comp (isCofinal_of_isIso _))

/-- Construct the `n`-th interleaved 3-simplex `Δ[3] ⟶ LTop.{u}` on
`(Shv(X), Shv(U (n + 1)), Shv(A n), Shv(U n))` via `Λ[3, 1]` inner horn filling. -/
private theorem exists_interleaved_cell_LTop [Small.{u} X]
    {A : ℕ → Set X} (hA : Monotone A) (hInt : ∀ n, A n ⊆ interior (A (n + 1)))
    {qEven : nerve TowerConePoset.{u + 2} ⟶ LTop.{u}}
    (hqEvenι : qEven ≫ LTop.{u}.ι =
      nerveMap (strictTowerPosetFunctor (openCoverSheafTower (interiorStage A)
        (monotone_interiorStage hA) spaces.{u})
        (fun n ↦ fullSubcategory_quasicategory (sheafObjects (interiorStage A n) spaces.{u}))
        (openCoverSheafCone (interiorStage A) (monotone_interiorStage hA) spaces.{u})
        (fullSubcategory_quasicategory (sheafObjects X spaces.{u}))) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
    (n : ℕ) :
    ∃ t : (Δ[3] : SSet.{u + 2}) ⟶ LTop.{u},
      stdSimplex.δ (2 : Fin 4) ≫ t = evenStep2Simplex.{u + 2} n ≫ qEven ∧
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ t ≫ LTop.{u}.ι =
        ((catInfinity.edgeEquiv
          ⟨(sheavesOfSpace (interiorStage A (n + 1)) spaces.{u} : SSet.{u + 1}),
            fullSubcategory_quasicategory _⟩
          ⟨(sheavesOfSpace (A n) spaces.{u} : SSet.{u + 1}),
            fullSubcategory_quasicategory _⟩).symm
          (sheafPullback ⟨Set.inclusion (hInt n), continuous_inclusion (hInt n)⟩)).val ∧
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ t ≫ LTop.{u}.ι =
        ((catInfinity.edgeEquiv
          ⟨(sheavesOfSpace (A n) spaces.{u} : SSet.{u + 1}),
            fullSubcategory_quasicategory _⟩
          ⟨(sheavesOfSpace (interiorStage A n) spaces.{u} : SSet.{u + 1}),
            fullSubcategory_quasicategory _⟩).symm
          (sheafPullback ⟨Set.inclusion (interior_subset (s := A n)),
            continuous_inclusion interior_subset⟩)).val ∧
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ t ≫ LTop.{u}.ι =
        ((catInfinity.edgeEquiv
          ⟨(sheavesOfSpace X spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
          ⟨(sheavesOfSpace (A n) spaces.{u} : SSet.{u + 1}),
            fullSubcategory_quasicategory _⟩).symm
          (sheafPullback ⟨(Subtype.val : A n → X), continuous_subtype_val⟩)).val := by
  let U : ℕ → Opens X := interiorStage A
  have hU : Monotone U := monotone_interiorStage hA
  let CX : SmallQuasicategory.{u + 1} :=
    ⟨(sheavesOfSpace X spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
  let CU (k : ℕ) : SmallQuasicategory.{u + 1} :=
    ⟨(sheavesOfSpace (U k) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
  let CA (k : ℕ) : SmallQuasicategory.{u + 1} :=
    ⟨(sheavesOfSpace (A k) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
  let inclAX : C(A n, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let inclAU : C(A n, U (n + 1)) := ⟨Set.inclusion (hInt n), continuous_inclusion (hInt n)⟩
  let inclUA : C(U n, A n) := ⟨Set.inclusion interior_subset, continuous_inclusion interior_subset⟩
  let pAX : CX.1 ⟶ (CA n).1 := sheafPullback inclAX
  let pAU : (CU (n + 1)).1 ⟶ (CA n).1 := sheafPullback inclAU
  let pUA : (CA n).1 ⟶ (CU n).1 := sheafPullback inclUA
  let rUX : CX.1 ⟶ (CU (n + 1)).1 :=
    sheafOpenRestriction (isOpenEmbedding_openInclusion (U (n + 1))) spaces.{u}
  let rUU : (CU (n + 1)).1 ⟶ (CU n).1 :=
    sheafOpenRestriction (isOpenEmbedding_openStepInclusion hU (Nat.le_succ n)) spaces.{u}
  let : CX.1.Quasicategory := CX.2
  let : (CU n).1.Quasicategory := (CU n).2
  let : (CU (n + 1)).1.Quasicategory := (CU (n + 1)).2
  let : (CA n).1.Quasicategory := (CA n).2
  have hHom0 : AreHomotopic rUU (pAU ≫ pUA) := by
    have hR : sheafDirectImage inclUA spaces.{u} ≫ sheafDirectImage inclAU spaces.{u} =
        sheafDirectImage (openStepInclusion hU (Nat.le_succ n)) spaces.{u} := by
      rw [← sheafDirectImage_comp]; rfl
    have hAdjComp : IsQuasicategoryLeftAdjoint (pAU ≫ pUA)
        (sheafDirectImage (openStepInclusion hU (Nat.le_succ n)) spaces.{u}) := by
      rw [← hR]
      exact isQuasicategoryLeftAdjoint_comp _ _ _ _
        (sheafPullback_isLeftAdjoint inclAU) (sheafPullback_isLeftAdjoint inclUA)
    exact (sheafOpenRestriction_isLeftAdjoint (isOpenEmbedding_openStepInclusion hU (Nat.le_succ n))
      spaces.{u}).areHomotopic_leftAdjoint_of_universe hAdjComp
  have hHom3 : AreHomotopic pAX (rUX ≫ pAU) := by
    have hR : sheafDirectImage inclAU spaces.{u} ≫
        sheafDirectImage (openInclusion (U (n + 1))) spaces.{u} =
        sheafDirectImage inclAX spaces.{u} := by
      rw [← sheafDirectImage_comp]; rfl
    have hAdjComp : IsQuasicategoryLeftAdjoint (rUX ≫ pAU) (sheafDirectImage inclAX spaces.{u}) := by
      rw [← hR]
      exact isQuasicategoryLeftAdjoint_comp _ _ _ _
        (sheafOpenRestriction_isLeftAdjoint (isOpenEmbedding_openInclusion (U (n + 1))) spaces.{u})
        (sheafPullback_isLeftAdjoint inclAU)
    exact (sheafPullback_isLeftAdjoint inclAX).areHomotopic_leftAdjoint_of_universe hAdjComp
  obtain ⟨f0, hf0_2, hf0_0, hf0_1⟩ := exists_twoSimplex_LTop_of_areHomotopic
    (isInfinityTopos_sheavesOfSpace (U (n + 1))) (isInfinityTopos_sheavesOfSpace (A n))
    (isInfinityTopos_sheavesOfSpace (U n))
    (isLTopMorphism_sheafPullback inclAU) (isLTopMorphism_sheafPullback inclUA)
    (isLTopMorphism_sheafOpenRestriction (isOpenEmbedding_openStepInclusion hU (Nat.le_succ n)))
    hHom0
  obtain ⟨f3, hf3_2, hf3_0, hf3_1⟩ := exists_twoSimplex_LTop_of_areHomotopic
    (isInfinityTopos_sheavesOfSpace X) (isInfinityTopos_sheavesOfSpace (U (n + 1)))
    (isInfinityTopos_sheavesOfSpace (A n))
    (isLTopMorphism_sheafOpenRestriction (isOpenEmbedding_openInclusion (U (n + 1))))
    (isLTopMorphism_sheafPullback inclAU) (isLTopMorphism_sheafPullback inclAX)
    hHom3
  let f2 : (Δ[2] : SSet.{u + 2}) ⟶ LTop.{u} := evenStep2Simplex.{u + 2} n ≫ qEven
  have hf2_0 : stdSimplex.δ (0 : Fin 3) ≫ f2 ≫ LTop.{u}.ι =
      ((catInfinity.edgeEquiv (CU (n + 1)) (CU n)).symm rUU).val :=
    openCover_evenStep2_δ0 hU hqEvenι n
  have hf2_2 : stdSimplex.δ (2 : Fin 3) ≫ f2 ≫ LTop.{u}.ι =
      ((catInfinity.edgeEquiv CX (CU (n + 1))).symm rUX).val :=
    openCover_evenStep2_δ2 hU hqEvenι n
  have h02 : stdSimplex.δ (1 : Fin 3) ≫ f0 = stdSimplex.δ (0 : Fin 3) ≫ f2 := by
    apply (cancel_mono LTop.{u}.ι).1
    rw [Category.assoc, Category.assoc, hf0_1, hf2_0]
  have h03 : stdSimplex.δ (2 : Fin 3) ≫ f0 = stdSimplex.δ (0 : Fin 3) ≫ f3 := by
    apply (cancel_mono LTop.{u}.ι).1
    rw [Category.assoc, Category.assoc, hf0_2, hf3_0]
  have h23 : stdSimplex.δ (2 : Fin 3) ≫ f2 = stdSimplex.δ (2 : Fin 3) ≫ f3 := by
    apply (cancel_mono LTop.{u}.ι).1
    rw [Category.assoc, hf2_2, Category.assoc, hf3_2]
  let h31 := mkHorn31 f0 f2 f3 h02 h03 h23
  obtain ⟨t, ht⟩ := Quasicategory.hornFilling (n := 3) (i := 1) (by decide) (by decide) h31
  have htFace (j : Fin 4) (hj : j ≠ 1) :
      stdSimplex.δ j ≫ t = if j = 0 then f0 else if j = 2 then f2 else f3 := by
    have hι : stdSimplex.δ j = horn.ι (1 : Fin 4) j hj ≫ Λ[3, 1].ι := (horn.ι_ι 1 j hj).symm
    rw [hι, Category.assoc, ← ht]
    exact horn.IsCompatible.ι_desc _ (j := j) hj
  refine ⟨t, htFace 2 (by decide), ?_, ?_, ?_⟩
  · rw [← Category.assoc (stdSimplex.δ (0 : Fin 4)), htFace 0 (by decide)]; exact hf0_2
  · rw [← Category.assoc (stdSimplex.δ (0 : Fin 4)), htFace 0 (by decide)]; exact hf0_0
  · rw [← Category.assoc (stdSimplex.δ (3 : Fin 4)), htFace 3 (by decide)]; exact hf3_1

/-- Identify the step transition `stage (n + 1) → stage n` of the odd subcone `qA` with a
functor homotopic to `sheafPullback (A n ↪ A (n + 1))`. -/
private theorem exists_exhaustion_step_transition [Small.{u} X]
    {A : ℕ → Set X} (hA : Monotone A) (hInt : ∀ n, A n ⊆ interior (A (n + 1)))
    {cInter : nerve TowerConePoset.{u + 2} ⟶ LTop.{u}}
    {τ : ℕ → ((Δ[3] : SSet.{u + 2}) ⟶ LTop.{u})}
    (hcCell : ∀ n : ℕ, cellSimplex.{u + 2} n ≫ cInter = τ n)
    (hτAU : ∀ n : ℕ,
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ τ n ≫ LTop.{u}.ι =
        ((catInfinity.edgeEquiv
          ⟨(sheavesOfSpace (interiorStage A (n + 1)) spaces.{u} : SSet.{u + 1}),
            fullSubcategory_quasicategory _⟩
          ⟨(sheavesOfSpace (A n) spaces.{u} : SSet.{u + 1}),
            fullSubcategory_quasicategory _⟩).symm
          (sheafPullback ⟨Set.inclusion (hInt n), continuous_inclusion (hInt n)⟩)).val)
    (hτUA : ∀ n : ℕ,
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ τ n ≫ LTop.{u}.ι =
        ((catInfinity.edgeEquiv
          ⟨(sheavesOfSpace (A n) spaces.{u} : SSet.{u + 1}),
            fullSubcategory_quasicategory _⟩
          ⟨(sheavesOfSpace (interiorStage A n) spaces.{u} : SSet.{u + 1}),
            fullSubcategory_quasicategory _⟩).symm
          (sheafPullback ⟨Set.inclusion (interior_subset (s := A n)),
            continuous_inclusion interior_subset⟩)).val)
    (n : ℕ) :
    ∃ (g : (sheavesOfSpace (A (n + 1)) spaces.{u} : SSet.{u + 1}) ⟶
        (sheavesOfSpace (A n) spaces.{u} : SSet.{u + 1})),
      (simplicialLeftConeDiagram.app (nerve NatTower.{u + 2}) ≫
          (nerveLeftCone towerConeInPoset.{u + 2} ≫ nerveMap oddConeFunctor.{u + 2} ≫ cInter) ≫
            LTop.{u}.ι).app
          (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (natTowerStep n)) =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv
          ⟨(sheavesOfSpace (A (n + 1)) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
          ⟨(sheavesOfSpace (A n) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩).symm
          g).val ∧
      AreHomotopic g (sheafPullback ⟨Set.inclusion (hA (Nat.le_succ n)),
        continuous_inclusion (hA (Nat.le_succ n))⟩) := by
  let U : ℕ → Opens X := interiorStage A
  let CU (k : ℕ) : SmallQuasicategory.{u + 1} :=
    ⟨(sheavesOfSpace (U k) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
  let CA (k : ℕ) : SmallQuasicategory.{u + 1} :=
    ⟨(sheavesOfSpace (A k) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
  let inclAU : C(A n, U (n + 1)) := ⟨Set.inclusion (hInt n), continuous_inclusion (hInt n)⟩
  let inclUA : C(U (n + 1), A (n + 1)) :=
    ⟨Set.inclusion interior_subset, continuous_inclusion interior_subset⟩
  let pAU : (CU (n + 1)).1 ⟶ (CA n).1 := sheafPullback inclAU
  let pUA : (CA (n + 1)).1 ⟶ (CU (n + 1)).1 := sheafPullback inclUA
  let : (CA n).1.Quasicategory := (CA n).2
  let : (CA (n + 1)).1.Quasicategory := (CA (n + 1)).2
  let : (CU (n + 1)).1.Quasicategory := (CU (n + 1)).2
  let qA : simplicialLeftCone (nerve NatTower.{u + 2}) ⟶ LTop.{u} :=
    nerveLeftCone towerConeInPoset.{u + 2} ≫ nerveMap oddConeFunctor.{u + 2} ≫ cInter
  let tri : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    oddStep2Simplex.{u + 2} n ≫ cInter ≫ LTop.{u}.ι
  have htri2 : stdSimplex.δ (2 : Fin 3) ≫ tri =
      ((catInfinity.edgeEquiv (CA (n + 1)) (CU (n + 1))).symm pUA).val := by
    dsimp only [tri]; rw [← Category.assoc, oddStep2Simplex_δ2, Category.assoc, Category.assoc,
      ← Category.assoc (cellSimplex _), hcCell (n + 1)]
    exact hτUA (n + 1)
  have htri0 : stdSimplex.δ (0 : Fin 3) ≫ tri =
      ((catInfinity.edgeEquiv (CU (n + 1)) (CA n)).symm pAU).val := by
    dsimp only [tri]; rw [← Category.assoc, oddStep2Simplex_δ0, Category.assoc, Category.assoc,
      ← Category.assoc (cellSimplex _), hcCell n]
    exact hτAU n
  have htri1 : stdSimplex.δ (1 : Fin 3) ≫ tri =
      SSet.yonedaEquiv.symm ((simplicialLeftConeDiagram.app (nerve NatTower.{u + 2}) ≫
        qA ≫ LTop.{u}.ι).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (natTowerStep n))) := by
    dsimp only [tri, qA]
    rw [← Category.assoc, oddStep2Simplex_δ1]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, Category.assoc,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  obtain ⟨stepFun, hStepEq, hHomComp⟩ := exists_edge_homotopic_comp_of_twoSimplex
    pUA pAU tri htri2 htri0
    ((simplicialLeftConeDiagram.app (nerve NatTower.{u + 2}) ≫ qA ≫ LTop.{u}.ι).app
      (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (natTowerStep n))) htri1
  have hHomPull : AreHomotopic (pUA ≫ pAU)
      (sheafPullback ⟨Set.inclusion (hA (Nat.le_succ n)),
        continuous_inclusion (hA (Nat.le_succ n))⟩) := by
    have hR : sheafDirectImage inclAU spaces.{u} ≫ sheafDirectImage inclUA spaces.{u} =
        sheafDirectImage ⟨Set.inclusion (hA (Nat.le_succ n)),
          continuous_inclusion (hA (Nat.le_succ n))⟩ spaces.{u} := by
      rw [← sheafDirectImage_comp]; rfl
    have hAdjComp : IsQuasicategoryLeftAdjoint (pUA ≫ pAU)
        (sheafDirectImage ⟨Set.inclusion (hA (Nat.le_succ n)),
          continuous_inclusion (hA (Nat.le_succ n))⟩ spaces.{u}) := by
      rw [← hR]
      exact isQuasicategoryLeftAdjoint_comp _ _ _ _
        (sheafPullback_isLeftAdjoint inclUA) (sheafPullback_isLeftAdjoint inclAU)
    exact hAdjComp.areHomotopic_leftAdjoint_of_universe
      (sheafPullback_isLeftAdjoint ⟨Set.inclusion (hA (Nat.le_succ n)),
        continuous_inclusion (hA (Nat.le_succ n))⟩)
  exact ⟨stepFun, hStepEq, hHomComp.trans hHomPull⟩

/-- **Unconditional open-interior exhaustion sheaf descent in `LTop.{u}` and `largeCatInfinity.{u}`
(Corrected HTT Proposition 7.1.5.8).**

Let `X` be any small topological space and let `A : ℕ → Set X` be a monotone sequence with
`(⋃ n, A n) = Set.univ` and `∀ n, A n ⊆ interior (A (n + 1))`. Then there exists a cone
`qA : simplicialLeftCone (nerve NatTower.{u + 2}) ⟶ LTop.{u}` such that:
1. `qA` is a **limit diagram in `LTop.{u}`**,
2. `qA ≫ LTop.{u}.ι` is a **limit diagram in `largeCatInfinity.{u}`**,
3. the apex of `qA` is `Shv(X)` and stage `n` of `qA` is `Shv(A n)`,
4. for every `n : ℕ`, the cone leg `apex → stage n` has underlying functor `sheafPullback (A n ↪ X)`,
5. for every `n : ℕ`, the step transition `stage (n + 1) → stage n` has underlying functor
   homotopic to `sheafPullback (A n ↪ A (n + 1))`.

This requires neither paracompactness, nor `PullbackToposHypothesis` (HTT 6.3.2.2(1)), nor the
global antiequivalence `LTop ≃ RTopᵒᵖ` (HTT 6.3.1.8), nor the refuted Lemma 7.1.5.7. -/
theorem exists_isLimitDiagram_exhaustionSheafCone_LTop [Small.{u} X]
    {A : ℕ → Set X} (hA : Monotone A) (hCov : (⋃ n, A n) = Set.univ)
    (hInt : ∀ n, A n ⊆ interior (A (n + 1))) :
    ∃ qA : simplicialLeftCone (nerve NatTower.{u + 2}) ⟶ LTop.{u},
      IsLimitDiagram qA ∧
      IsLimitDiagram (qA ≫ LTop.{u}.ι) ∧
      (∀ n : ℕ,
        SSet.yonedaEquiv (leftConeEdge (qA ≫ LTop.{u}.ι) (nerveEquiv.symm (towerStage n))) =
          SSet.yonedaEquiv ((catInfinity.edgeEquiv
            ⟨(sheavesOfSpace X spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
            ⟨(sheavesOfSpace (A n) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩).symm
            (sheafPullback ⟨(Subtype.val : A n → X), continuous_subtype_val⟩)).val) ∧
      (∀ n : ℕ, ∃ (g : (sheavesOfSpace (A (n + 1)) spaces.{u} : SSet.{u + 1}) ⟶
          (sheavesOfSpace (A n) spaces.{u} : SSet.{u + 1})),
        (simplicialLeftConeDiagram.app (nerve NatTower.{u + 2}) ≫ qA ≫ LTop.{u}.ι).app
            (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (natTowerStep n)) =
          SSet.yonedaEquiv ((catInfinity.edgeEquiv
            ⟨(sheavesOfSpace (A (n + 1)) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
            ⟨(sheavesOfSpace (A n) spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩).symm
            g).val ∧
        AreHomotopic g (sheafPullback ⟨Set.inclusion (hA (Nat.le_succ n)),
          continuous_inclusion (hA (Nat.le_succ n))⟩)) := by
  -- Note: state the transition homotopy cleanly via `exists_twoSimplex` on `(2n+3, 2n+2, 2n+1)`!
  -- First, obtain the unconditional open-cover limit cone `qOpen` for `U n := interiorStage A n`.
  let U : ℕ → Opens X := interiorStage A
  have hU : Monotone U := monotone_interiorStage hA
  have hUCov : (⋃ n, (U n : Set X)) = Set.univ := iUnion_interiorStage hCov hInt
  obtain ⟨qOpen, hqOpenι, hqOpenLim⟩ :=
    exists_isLimitDiagram_openCoverSheafCone_LTop U hU hUCov
  have hqOpenCatInf : IsLimitDiagram (qOpen ≫ LTop.{u}.ι) := by
    rw [hqOpenι]
    exact isLimitDiagram_openCoverSheafCone_largeCatInfinity U hU hUCov
  -- Transport `qOpen` to `qEven : nerve TowerConePoset.{u + 2} ⟶ LTop.{u}` via `towerConePosetIso`.
  let qEven : nerve TowerConePoset.{u + 2} ⟶ LTop.{u} :=
    towerConePosetIso.{u + 2}.inv ≫ qOpen
  have hqEven_comp : nerveLeftCone towerConeInPoset.{u + 2} ≫ qEven = qOpen := by
    dsimp only [qEven, towerConePosetIso]
    exact Iso.hom_inv_id_assoc _ qOpen
  -- Identify `qEven ≫ LTop.{u}.ι` with `nerveMap FOpen ≫ ordinaryToSimplicialNerve _`.
  let FOpen := strictTowerPosetFunctor (openCoverSheafTower U hU spaces.{u})
    (fun n ↦ fullSubcategory_quasicategory (sheafObjects (U n) spaces.{u}))
    (openCoverSheafCone U hU spaces.{u})
    (fullSubcategory_quasicategory (sheafObjects X spaces.{u}))
  have hqEvenι : qEven ≫ LTop.{u}.ι =
      nerveMap FOpen ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
    have : IsIso (nerveLeftCone towerConeInPoset.{u + 2}) := isIso_nerveLeftCone_towerConeInPoset
    apply (cancel_epi (nerveLeftCone towerConeInPoset.{u + 2})).1
    rw [← Category.assoc, hqEven_comp, hqOpenι, strictTowerCone]
  -- For each `n : ℕ`, construct the 3-simplex `τ n : Δ[3] ⟶ LTop.{u}` on
  -- `(Shv(X), Shv(U (n + 1)), Shv(A n), Shv(U n))` via `Λ[3, 1]` horn filling.
  have hτ (n : ℕ) := exists_interleaved_cell_LTop hA hInt hqEvenι n
  let τ (n : ℕ) := (hτ n).choose
  have hτ2 (n : ℕ) := (hτ n).choose_spec.1
  have hτAU (n : ℕ) := (hτ n).choose_spec.2.1
  have hτUA (n : ℕ) := (hτ n).choose_spec.2.2.1
  have hτAX (n : ℕ) := (hτ n).choose_spec.2.2.2
  -- Extend `(qEven, τ)` to the full interleaved cone `cInter : nerve TowerConePoset ⟶ LTop.{u}`!
  obtain ⟨cInter, hcEven, hcCell⟩ := exists_extension_of_interleavedConeSub qEven τ hτ2
  -- By cofinality of `evenNatFunctor`, `nerveLeftCone towerConeInPoset ≫ cInter` is a limit
  -- diagram in BOTH `LTop.{u}` and `largeCatInfinity.{u}`!
  have hEvenComp : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ
        nerveMap evenNatFunctor.{u + 2}.op) ≫
      (nerveLeftCone towerConeInPoset.{u + 2} ≫ cInter) = qOpen := by
    calc
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ nerveMap evenNatFunctor.{u + 2}.op) ≫
          (nerveLeftCone towerConeInPoset.{u + 2} ≫ cInter)
        = (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ nerveMap evenNatFunctor.{u + 2}.op) ≫
            nerveLeftCone towerConeInPoset.{u + 2}) ≫ cInter := by
          rw [Category.assoc]
      _ = (nerveLeftCone towerConeInPoset.{u + 2} ≫ nerveMap evenConeFunctor.{u + 2}) ≫ cInter := by
          exact congrArg (· ≫ cInter) (nerveLeftCone_reindex (f := fun n ↦ 2 * n)
            (fun _ _ h ↦ Nat.mul_le_mul_left 2 h))
      _ = nerveLeftCone towerConeInPoset.{u + 2} ≫ qEven := by
          rw [Category.assoc, hcEven]
      _ = qOpen := hqEven_comp
  have hcInterLim : IsLimitDiagram (nerveLeftCone towerConeInPoset.{u + 2} ≫ cInter) := by
    refine (isLimitDiagram_restrict_iff_of_op_cofinal (g := nerveMap evenNatFunctor.{u + 2}.op)
      (isCofinal_op_nerveMap_op evenNatFunctor.{u + 2} isCofinal_nerveMap_evenNatFunctor) _).2 ?_
    rw [hEvenComp]; exact hqOpenLim
  have hcInterCatInf : IsLimitDiagram ((nerveLeftCone towerConeInPoset.{u + 2} ≫ cInter) ≫ LTop.{u}.ι) := by
    refine (isLimitDiagram_restrict_iff_of_op_cofinal (g := nerveMap evenNatFunctor.{u + 2}.op)
      (isCofinal_op_nerveMap_op evenNatFunctor.{u + 2} isCofinal_nerveMap_evenNatFunctor) _).2 ?_
    rw [← Category.assoc, hEvenComp]; exact hqOpenCatInf
  -- Restrict `cInter` along `oddConeFunctor` to obtain `qA`!
  let qA : simplicialLeftCone (nerve NatTower.{u + 2}) ⟶ LTop.{u} :=
    nerveLeftCone towerConeInPoset.{u + 2} ≫ nerveMap oddConeFunctor.{u + 2} ≫ cInter
  have hOddCofinal : IsCofinal (SSet.opFunctor.map (nerveMap oddNatFunctor.{u + 2}.op)) :=
    isCofinal_op_nerveMap_op oddNatFunctor.{u + 2} isCofinal_nerveMap_oddNatFunctor
  have hqA_eq : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ
        nerveMap oddNatFunctor.{u + 2}.op) ≫
      (nerveLeftCone towerConeInPoset.{u + 2} ≫ cInter) = qA := by
    calc
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ nerveMap oddNatFunctor.{u + 2}.op) ≫
          (nerveLeftCone towerConeInPoset.{u + 2} ≫ cInter)
        = (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ nerveMap oddNatFunctor.{u + 2}.op) ≫
            nerveLeftCone towerConeInPoset.{u + 2}) ≫ cInter := by
          rw [Category.assoc]
      _ = (nerveLeftCone towerConeInPoset.{u + 2} ≫ nerveMap oddConeFunctor.{u + 2}) ≫ cInter := by
          exact congrArg (· ≫ cInter) (nerveLeftCone_reindex (f := fun n ↦ 2 * n + 1)
            (fun _ _ h ↦ Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1))
      _ = qA := Category.assoc _ _ _
  refine ⟨qA, ?_, ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [← hqA_eq]
    exact (isLimitDiagram_restrict_iff_of_op_cofinal hOddCofinal _).1 hcInterLim
  · rw [← hqA_eq, Category.assoc]
    exact (isLimitDiagram_restrict_iff_of_op_cofinal hOddCofinal _).1 hcInterCatInf
  · -- Cone leg `apex → stage n` of `qA` is `δ₁ ∘ δ₃ ∘ τ n = pAX n`!
    let rawEdge : (Δ[1] : SSet.{u + 2}) ⟶ simplicialLeftCone (nerve NatTower.{u + 2}) :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage n)))
    change SSet.yonedaEquiv (rawEdge ≫ (nerveLeftCone towerConeInPoset.{u + 2} ≫
        nerveMap oddConeFunctor.{u + 2} ≫ cInter) ≫ LTop.{u}.ι) = _
    have hLeg : rawEdge ≫ (nerveLeftCone towerConeInPoset.{u + 2} ≫
        nerveMap oddConeFunctor.{u + 2} ≫ cInter) ≫ LTop.{u}.ι =
        stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ τ n ≫ LTop.{u}.ι := by
      calc
        rawEdge ≫ (nerveLeftCone towerConeInPoset.{u + 2} ≫
            nerveMap oddConeFunctor.{u + 2} ≫ cInter) ≫ LTop.{u}.ι
          = (rawEdge ≫ nerveLeftCone towerConeInPoset.{u + 2} ≫ nerveMap oddConeFunctor.{u + 2}) ≫
              cInter ≫ LTop.{u}.ι := by simp only [Category.assoc]
        _ = (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ cellSimplex.{u + 2} n) ≫
              cInter ≫ LTop.{u}.ι :=
            congrArg (· ≫ cInter ≫ LTop.{u}.ι) (oddCone_rawEdge_eq_cellSimplex.{u + 2} n)
        _ = stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ τ n ≫ LTop.{u}.ι := by
            simp only [Category.assoc, ← Category.assoc (cellSimplex.{u + 2} n), hcCell n]
    rw [hLeg]
    exact congrArg SSet.yonedaEquiv (hτAX n)
  · exact exists_exhaustion_step_transition hA hInt hcCell hτAU hτUA n

end ExhaustionLTopDescent

end

end HigherToposTheory.ExhaustionSheafColimit
