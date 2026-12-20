module

public import HigherToposTheory.Chapter1.CellTreeSaturation

/-!
# Assembly over lower stages

The limit steps of HTT A.1.5.7 and A.1.5.11 assemble diagrams on an increasing
well-ordered cover by lower subsets. Place each vertex at its first stage.
An arrow is the actual arrow at its target's first stage, with its source
transported to that stage by the given comparisons.

See [HTT A.1.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=819)
and [A.1.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=825),
April 9, 2017 edition, printed pp. 801–802 and 806–807.
-/

@[expose] public section

open CategoryTheory

universe i w v u

namespace HigherToposTheory

variable {I : Type i} [LinearOrder I] {A : Type w} [PartialOrder A]

/-- The functor between lower-stage index categories induced by subset inclusion. -/
abbrev lowerStageInclusion {B E : Set A} (h : B ⊆ E) : B ⥤ E :=
  (show Monotone (Set.inclusion h) from fun _ _ hab ↦ hab).functor

/-- Diagrams on nested lower subsets with coherent comparisons to later restrictions. -/
structure LowerStageDiagram (stage : I → Set A) (C : Type u) [Category.{v} C] where
  monotone : Monotone stage
  isLower : ∀ i, IsLowerSet (stage i)
  cover : ∀ a, ∃ i, a ∈ stage i
  diagram : ∀ i, stage i ⥤ C
  transition : ∀ {i j} (h : i ≤ j), diagram i ≅ lowerStageInclusion (monotone h) ⋙ diagram j
  transition_comp : ∀ {i j k} (h : i ≤ j) (h' : j ≤ k) (a : stage i),
    (transition h).hom.app a ≫ (transition h').hom.app ⟨a, monotone h a.2⟩ =
      (transition (h.trans h')).hom.app a

namespace LowerStageDiagram

variable {stage : I → Set A} {C : Type u} [Category.{v} C]
  (T : LowerStageDiagram stage C)

@[simp]
theorem transition_refl {i : I} (a : stage i) :
    (T.transition (le_rfl : i ≤ i)).hom.app a = 𝟙 _ := by
  have h := T.transition_comp (le_rfl : i ≤ i) le_rfl a
  exact (cancel_mono ((T.transition (le_rfl : i ≤ i)).hom.app a)).mp
    (h.trans (Category.id_comp _).symm)

/-- The first stage containing the vertex. -/
noncomputable def first [WellFoundedLT I] (a : A) : I :=
  WellFoundedLT.min {i | a ∈ stage i} (T.cover a)

theorem mem_first [WellFoundedLT I] (a : A) : a ∈ stage (T.first a) :=
  WellFounded.min_mem wellFounded_lt {i | a ∈ stage i} (T.cover a)

theorem first_le [WellFoundedLT I] {a : A} {i : I} (ha : a ∈ stage i) : T.first a ≤ i :=
  WellFoundedLT.min_le (s := {i | a ∈ stage i}) ha

theorem first_mono [WellFoundedLT I] : Monotone T.first :=
  fun _ b hab ↦ T.first_le (T.isLower _ hab (T.mem_first b))

/-- The vertex in its first stage. -/
noncomputable def firstVertex [WellFoundedLT I] (a : A) : stage (T.first a) :=
  ⟨a, T.mem_first a⟩

private theorem transition_naturality {i j : I} (h : i ≤ j) {a b : A}
    (ha : a ∈ stage i) (hb : b ∈ stage i) (hab : a ≤ b) :
    (T.diagram i).map (homOfLE hab : (⟨a, ha⟩ : stage i) ⟶ ⟨b, hb⟩) ≫
        (T.transition h).hom.app ⟨b, hb⟩ =
      (T.transition h).hom.app ⟨a, ha⟩ ≫
        (T.diagram j).map
          (homOfLE hab : (⟨a, T.monotone h ha⟩ : stage j) ⟶ ⟨b, T.monotone h hb⟩) :=
  (T.transition h).hom.naturality _

variable [WellFoundedLT I]

section Assembly

private noncomputable def arrow {a b : A} (hab : a ≤ b) :
    (T.diagram (T.first a)).obj (T.firstVertex a) ⟶
      (T.diagram (T.first b)).obj (T.firstVertex b) :=
  (T.transition (T.first_mono hab)).hom.app (T.firstVertex a) ≫
    (T.diagram (T.first b)).map
      (homOfLE hab :
        (⟨a, T.isLower _ hab (T.mem_first b)⟩ : stage (T.first b)) ⟶ T.firstVertex b)

private theorem arrow_comp {a b c : A} (hab : a ≤ b) (hbc : b ≤ c) :
    T.arrow hab ≫ T.arrow hbc = T.arrow (hab.trans hbc) := by
  have memB := T.mem_first b
  have memA := T.isLower _ hab memB
  have memC := T.mem_first c
  have memBC := T.isLower _ hbc memC
  have memAC := T.isLower _ hab memBC
  let j := T.first b
  let k := T.first c
  let e : (T.diagram (T.first a)).obj (T.firstVertex a) ⟶ (T.diagram j).obj ⟨a, memA⟩ :=
    (T.transition (T.first_mono hab)).hom.app (T.firstVertex a)
  let f := (T.diagram j).map (homOfLE hab : (⟨a, memA⟩ : stage j) ⟶ ⟨b, memB⟩)
  let g := (T.diagram k).map (homOfLE hab : (⟨a, memAC⟩ : stage k) ⟶ ⟨b, memBC⟩)
  let h := (T.diagram k).map (homOfLE hbc : (⟨b, memBC⟩ : stage k) ⟶ ⟨c, memC⟩)
  let eA : (T.diagram j).obj ⟨a, memA⟩ ⟶ (T.diagram k).obj ⟨a, memAC⟩ :=
    (T.transition (T.first_mono hbc)).hom.app ⟨a, memA⟩
  let eB : (T.diagram j).obj ⟨b, memB⟩ ⟶ (T.diagram k).obj ⟨b, memBC⟩ :=
    (T.transition (T.first_mono hbc)).hom.app ⟨b, memB⟩
  have naturality : f ≫ eB = eA ≫ g := T.transition_naturality _ _ _ _
  let eAC : (T.diagram (T.first a)).obj (T.firstVertex a) ⟶ (T.diagram k).obj ⟨a, memAC⟩ :=
    (T.transition (T.first_mono (hab.trans hbc))).hom.app (T.firstVertex a)
  have trans : e ≫ eA = eAC :=
    T.transition_comp (T.first_mono hab) (T.first_mono hbc) (T.firstVertex a)
  have comp : g ≫ h =
      (T.diagram k).map
        (homOfLE (hab.trans hbc) : (⟨a, memAC⟩ : stage k) ⟶ ⟨c, memC⟩) :=
    ((T.diagram k).map_comp _ _).symm
  change (e ≫ f) ≫ eB ≫ h = _
  have fac : (e ≫ f) ≫ eB ≫ h = (e ≫ eA) ≫ g ≫ h := by
    simpa only [Category.assoc] using
      congrArg (fun m ↦ e ≫ m ≫ h) naturality
  rw [fac, trans, comp]
  rfl

/-- Assemble the actual diagram, placing each object at its first stage. -/
noncomputable def assemble : A ⥤ C where
  obj a := (T.diagram (T.first a)).obj (T.firstVertex a)
  map {a b} f :=
    (T.transition (T.first_mono (leOfHom f))).hom.app (T.firstVertex a) ≫
      (T.diagram (T.first b)).map
        (homOfLE (leOfHom f) :
          (⟨a, T.isLower _ (leOfHom f) (T.mem_first b)⟩ : stage (T.first b)) ⟶ T.firstVertex b)
  map_id a := by
    change T.arrow (le_refl a) = 𝟙 _
    unfold arrow
    rw [T.transition_refl]
    change 𝟙 _ ≫ (T.diagram (T.first a)).map (𝟙 _) = 𝟙 _
    simp
  map_comp f g := by
    exact (arrow_comp T (leOfHom f) (leOfHom g)).symm

theorem assemble_obj (a : A) :
    T.assemble.obj a = (T.diagram (T.first a)).obj (T.firstVertex a) :=
  rfl

/-- The map at the target's first stage, preceded by the change of representative. -/
theorem assemble_map {a b : A} (hab : a ≤ b) :
    T.assemble.map (homOfLE hab) =
      (T.transition (T.first_mono hab)).hom.app (T.firstVertex a) ≫
        (T.diagram (T.first b)).map
          (homOfLE hab :
            (⟨a, T.isLower _ hab (T.mem_first b)⟩ : stage (T.first b)) ⟶ T.firstVertex b) :=
  rfl

/-- The global diagram restricts to each given stage by its actual comparison. -/
noncomputable def restrictIso (i : I) : CellTree.restrict T.assemble (stage i) ≅ T.diagram i :=
  NatIso.ofComponents (fun a ↦ (T.transition (T.first_le a.2)).app (T.firstVertex a.1))
    (by
      intro a b f
      let hab : a.1 ≤ b.1 := leOfHom f
      let h : T.first b.1 ≤ i := T.first_le b.2
      have ha := T.isLower _ hab (T.mem_first b.1)
      let e : (T.diagram (T.first a.1)).obj (T.firstVertex a.1) ⟶
          (T.diagram (T.first b.1)).obj ⟨a, ha⟩ :=
        (T.transition (T.first_mono hab)).hom.app (T.firstVertex a.1)
      let g := (T.diagram (T.first b.1)).map
        (homOfLE hab : (⟨a, ha⟩ : stage (T.first b.1)) ⟶ T.firstVertex b.1)
      let eA : (T.diagram (T.first b.1)).obj ⟨a, ha⟩ ⟶ (T.diagram i).obj a :=
        (T.transition h).hom.app ⟨a, ha⟩
      let eB : (T.diagram (T.first b.1)).obj (T.firstVertex b.1) ⟶ (T.diagram i).obj b :=
        (T.transition h).hom.app (T.firstVertex b.1)
      let eAi : (T.diagram (T.first a.1)).obj (T.firstVertex a.1) ⟶ (T.diagram i).obj a :=
        (T.transition (T.first_le a.2)).hom.app (T.firstVertex a.1)
      have naturality : g ≫ eB = eA ≫ (T.diagram i).map f :=
        T.transition_naturality h ha (T.mem_first b.1) hab
      have trans : e ≫ eA = eAi :=
        T.transition_comp (T.first_mono hab) h (T.firstVertex a.1)
      change (e ≫ g) ≫ eB = eAi ≫ (T.diagram i).map f
      rw [Category.assoc, naturality, ← Category.assoc, trans])

theorem restrictIso_hom_app (i : I) (a : stage i) :
    (T.restrictIso i).hom.app a = (T.transition (T.first_le a.2)).hom.app (T.firstVertex a.1) :=
  rfl

/-- The restriction isomorphisms cooperate with the original stage comparisons. -/
@[reassoc]
theorem restrictIso_hom_app_transition {i j : I} (h : i ≤ j) (a : stage i) :
    (T.restrictIso i).hom.app a ≫ (T.transition h).hom.app a =
      (T.restrictIso j).hom.app ⟨a, T.monotone h a.2⟩ :=
  T.transition_comp (T.first_le a.2) h (T.firstVertex a.1)

end Assembly

end LowerStageDiagram

end HigherToposTheory
