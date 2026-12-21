module

public import HigherToposTheory.Chapter5.SimplicialObjectPresentation
public import HigherToposTheory.Chapter5.DerivedQuillenSimplicialModels

/-! Transport of the original model classes and Quillen data along the object presentation. -/

@[expose] public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite
open scoped Simplicial

noncomputable section

universe u v w a b

namespace HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment V

variable (C : Type v) [EnrichedCategory V C] [ModelCategory (U C)]

local instance : CategoryWithCofibrations (U (Objects.{a} C)) :=
  ⟨(cofibrations (U C)).inverseImage (ordinary C).inverse⟩

local instance : CategoryWithFibrations (U (Objects.{a} C)) :=
  ⟨(fibrations (U C)).inverseImage (ordinary C).inverse⟩

local instance : CategoryWithWeakEquivalences (U (Objects.{a} C)) :=
  ⟨(weakEquivalences (U C)).inverseImage (ordinary C).inverse⟩

/-- The presented model, with classes detected in the original model category. -/
@[implicit_reducible] def model : ModelCategory (U (Objects.{a} C)) :=
  ModelCategory.transport (ordinary C).symm rfl rfl rfl

attribute [local instance] model

set_option backward.isDefEq.respectTransparency false in
theorem isCofibrant_iff (x : Objects.{a} C) :
    IsCofibrant (ForgetEnrichment.of V x) ↔ IsCofibrant (ForgetEnrichment.of V x.down) := by
  let E := (ordinary.{u, v, a} C).inverse
  let z : U (Objects.{a} C) := ForgetEnrichment.of V x
  exact (isCofibrant_iff_of_isInitial (initial.to z) initialIsInitial).trans
    ((Iff.intro (fun h ↦ ⟨h.1⟩) (fun h ↦ ⟨h.1⟩)).trans
      (isCofibrant_iff_of_isInitial (E.map (initial.to z))
        (initialIsInitial.isInitialObj E _)).symm)

set_option backward.isDefEq.respectTransparency false in
theorem isFibrant_iff (x : Objects.{a} C) :
    IsFibrant (ForgetEnrichment.of V x) ↔ IsFibrant (ForgetEnrichment.of V x.down) := by
  let E := (ordinary.{u, v, a} C).inverse
  let z : U (Objects.{a} C) := ForgetEnrichment.of V x
  exact (isFibrant_iff_of_isTerminal (terminal.from z) terminalIsTerminal).trans
    ((Iff.intro (fun h ↦ ⟨h.1⟩) (fun h ↦ ⟨h.1⟩)).trans
      (isFibrant_iff_of_isTerminal (E.map (terminal.from z))
        (terminalIsTerminal.isTerminalObj E _)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The presented model satisfies the Hom axioms from the original tensors and cotensors. -/
def homAxioms (h : IsSimplicialModelCategory.{u} (U C)) :
    HomAxioms.{u, max v a} (Objects.{max u a} C) where
  homTerminal x := by
    let E := (ordinary.{u, v, max u a} C).inverse
    let ht := terminalIsTerminal.isTerminalObj E (⊤_ (U (Objects.{max u a} C)))
    exact (terminalHomOfTensor h.choose (E.obj x)).ofIso
      (((eHomFunctor V (U C)).obj (op (E.obj x))).mapIso (terminalIsTerminal.uniqueUpToIso ht))
  initialHom y := by
    let E := (ordinary.{u, v, max u a} C).inverse
    let hi := initialIsInitial.isInitialObj E (⊥_ (U (Objects.{max u a} C)))
    exact (initialHomOfCotensor h.choose (E.obj y)).ofIso
      (((eHomFunctor V (U C)).flip.obj (E.obj y)).mapIso (initialIsInitial.uniqueUpToIso hi).op.symm)
  gap i p ci fp := by
    let E := (ordinary.{u, v, max u a} C).inverse
    let : Cofibration (E.map i) := ⟨ci.1⟩
    let : Fibration (E.map p) := ⟨fp.1⟩
    have hEq : homGap.{u, max v a} (Objects.{max u a} C) i p =
        SimplicialTensorCotensor.mappingComparison.{u} (E.map i) (E.map p) := rfl
    rw [hEq]
    have hg := mappingComparisonOfModelCompatible h.choose h.choose_spec (E.map i) (E.map p)
    exact ⟨hg.1, fun he ↦ hg.2 (he.elim (fun h ↦ .inl ⟨h.1⟩) (fun h ↦ .inr ⟨h.1⟩))⟩

variable {C} {D : Type w} [EnrichedCategory V D] [ModelCategory (U D)]
  {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}

/-- The ordinary adjunction has the same Hom equivalence after relabeling objects. -/
def ordinaryAdjunction (adj : F.forget ⊣ G.forget) :
    (map.{u, v, w, a, b} F).forget ⊣ (map.{u, w, v, b, a} G).forget :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun x y ↦ adj.homEquiv ((ordinary C).inverse.obj x) ((ordinary D).inverse.obj y)
      homEquiv_naturality_left_symm := fun f g ↦ adj.homEquiv_naturality_left_symm f g
      homEquiv_naturality_right := fun f g ↦ adj.homEquiv_naturality_right f g }

/-- The original Quillen condition holds for the object presentation. -/
theorem quillen {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj) :
    IsQuillenAdjunction (ordinaryAdjunction.{u, v, w, a, b} adj) :=
  ⟨fun _ _ i hi ↦ q.map_cofibration i hi, fun _ _ i hi ↦ q.map_trivialCofibration i hi⟩

end HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
