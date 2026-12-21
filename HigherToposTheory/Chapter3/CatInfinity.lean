module

public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter3.MarkedMappingOverPoint
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter2.InnerFibrationsJoyal
public import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

/-!
# The ∞-category of small ∞-categories

[HTT §3.0](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=162) (April 9, 2017, printed
pp. 144–145, PDF pp. 162–163) builds `Cat∞` as the simplicial nerve of a simplicial category
whose objects are the small ∞-categories and whose mapping spaces are the maximal Kan
subcomplexes of the functor ∞-categories.

## Universes

As for the ∞-category of spaces (`spaces`, Remark 1.2.16.4), the small sets are those of
`Type u`, so a small ∞-category is a quasicategory in `SSet.{u}`. These are the objects of
`SmallQuasicategory.{u}`, a type in `Type (u + 1)`. The simplicial category
`catInfinitySimplicial.{u}` reuses the enrichment of `SmallQuasicategory` from
`HigherToposTheory.Chapter3.AmbientMarkedEvaluation`. Its hom object from `C` to `D` is the
sharp mapping space `Map♯(C♮, D♮)` of the universe lifts `C↑, D↑` in `SSet.{u + 1}` with their
natural markings, so it lies in `SSet.{u + 1}`. The nerve `catInfinity.{u}` is therefore a
simplicial set in `SSet.{u + 1}`, exactly like `spaces.{u}`. Each hom object is isomorphic to
the lift of a Kan complex in `SSet.{u}`, namely the equivalence core of the small functor
quasicategory `Fun(C, D) = (ihom C).obj D` (`catInfinity.homIsoULiftEquivalenceCore`). So the
mapping spaces are small up to the lift, as in the source. This is an isomorphism for each hom
object separately, compatible with the inclusions into `Fun(C↑, D↑)`; no compatibility with
composition is stated for it, and composition is described on the lifted side
(`catInfinity.eComp_homInclusion`). Working with the lifted mapping
spaces makes the comparison with the ambient opposite category of §3.3.2 an equality of
simplicial categories, so the comparison of nerves is an isomorphism
(`catInfinity.oppositeIso`).

The large variant of Remark 3.0.0.5 is `largeCatInfinity.{u} = catInfinity.{u + 1}` in
`SSet.{u + 2}`, built from the quasicategories in `SSet.{u + 1}`. This mirrors `largeSpaces`.
Every type in `Type u` is the vertex type of a constant simplicial set, which is a Kan complex
and so a quasicategory. Hence the vertices of `catInfinity.{u}` do not form a `u`-small type
(`not_small_catInfinity`), and those of `largeCatInfinity.{u}` are not `(u + 1)`-small. These
are consistency checks of the universe reading; the remark itself only fixes notation.

## Statements

* Definition 3.0.0.1. `catInfinitySimplicial` and `catInfinity`. The hom object from `C` to
  `D` embeds in `Fun(C↑, D↑)` by `catInfinity.homInclusion`. Its image is the equivalence core
  (`catInfinity.range_homInclusion`), which is the greatest Kan subcomplex
  (`catInfinity.isGreatest_range_homInclusion`). The proof uses the transported sharp-core
  mapping spaces of `MarkedMappingSpaces` (`MarkedSSet.sharpMapOver_natural_eq_equivalenceCore`,
  `MarkedSSet.sharpMapOver_eq_preimage`) over the point and `MarkedSSet.flatMapOverPointIso`.
  The small form is `catInfinity.homIsoULiftEquivalenceCore`.
* Remark 3.0.0.2. Composition is strictly associative (`catInfinity.eComp_assoc`, the
  associativity axiom of the enriched category). A vertex of a hom object is a map of simplicial
  sets (`catInfinity.homPointEquiv`, `catInfinity.homVertexEquiv`), and enriched composition of
  vertices is composition of maps (`catInfinity.homPointEquiv_comp`,
  `catInfinity.homPointEquiv_id`, `catInfinity.homVertexEquiv_symm_comp`).
* Remark 3.0.0.3. The hom objects are Kan complexes (`catInfinity.kanComplex_hom`), so
  `catInfinity` is a quasicategory by Proposition 1.1.5.10 (`catInfinity.quasicategory`).
* Remark 3.0.0.4. Vertices of `catInfinity` are small quasicategories
  (`catInfinity.vertexEquiv`), edges from `C` to `D` are maps `C ⟶ D`
  (`catInfinity.edgeEquiv`). A 2-morphism from `f` to `g` is an edge of the hom object between
  the vertices of `f` and `g`, which go to the lifts of `f` and `g` in `Fun(C↑, D↑)`
  (`catInfinity.homInclusion_app_vertex`). An edge of `Fun(C↑, D↑)`, a natural transformation,
  lies in the hom object exactly when it is invertible in the homotopy category
  (`catInfinity.edge_mem_range_homInclusion_iff`). The 2-simplices of the nerve are described
  in `HigherToposTheory.Chapter3.CatInfinityTriangles`.
* Remark 3.0.0.5. `largeCatInfinity`, with `not_small_largeCatInfinity`.

The comparison with the ambient diagram of §3.3.2 is `catInfinity.oppositeIso :
catInfinity.op ≅ ambientOppositeCatInfinity`. It is the nerve-opposite isomorphism of the
same enriched category, and on vertices it sends `C` to `op C` (`catInfinity.oppositeIso_vertex`).
The source's mention of ∞-bicategories, which would keep the non-invertible natural
transformations, is a comment and is not formalized.
-/

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v u

namespace HigherToposTheory

noncomputable section

/-! ### The equivalence core and the universe lift -/

section ULift

variable {Z : SSet.{u}}

private abbrev L := SSet.uliftFunctor.{v, u}

private theorem invStruct_ulift_iff (s : Z _⦋1⦌) :
    Nonempty (Edge.mk' (show (L.obj Z) _⦋1⦌ from ULift.up s)).InvStruct ↔
      Nonempty (Edge.mk' s).InvStruct := by
  constructor
  · rintro ⟨I⟩
    exact ⟨⟨Edge.mk (ULift.down I.inv.edge) (congrArg ULift.down I.inv.src_eq)
        (congrArg ULift.down I.inv.tgt_eq),
      Edge.CompStruct.mk (ULift.down I.homInvId.simplex) (congrArg ULift.down I.homInvId.d₂)
        (congrArg ULift.down I.homInvId.d₀) (congrArg ULift.down I.homInvId.d₁),
      Edge.CompStruct.mk (ULift.down I.invHomId.simplex) (congrArg ULift.down I.invHomId.d₂)
        (congrArg ULift.down I.invHomId.d₀) (congrArg ULift.down I.invHomId.d₁)⟩⟩
  · rintro ⟨I⟩
    exact ⟨⟨Edge.mk (show (L.obj Z) _⦋1⦌ from ULift.up I.inv.edge)
        (congrArg ULift.up I.inv.src_eq) (congrArg ULift.up I.inv.tgt_eq),
      Edge.CompStruct.mk (show (L.obj Z) _⦋2⦌ from ULift.up I.homInvId.simplex)
        (congrArg ULift.up I.homInvId.d₂) (congrArg ULift.up I.homInvId.d₀)
        (congrArg ULift.up I.homInvId.d₁),
      Edge.CompStruct.mk (show (L.obj Z) _⦋2⦌ from ULift.up I.invHomId.simplex)
        (congrArg ULift.up I.invHomId.d₂) (congrArg ULift.up I.invHomId.d₀)
        (congrArg ULift.up I.invHomId.d₁)⟩⟩

/-- A simplex lies in the equivalence core of the universe lift exactly when the simplex it
lifts lies in the equivalence core: inverse edges and inverse triangles move across the lift. -/
theorem mem_equivalenceCore_uliftFunctor_iff {n : SimplexCategoryᵒᵖ} (σ : Z.obj n) :
    (show ((SSet.uliftFunctor.{v, u}).obj Z).obj n from ULift.up σ) ∈
      (equivalenceCore ((SSet.uliftFunctor.{v, u}).obj Z)).obj n ↔
      σ ∈ (equivalenceCore Z).obj n :=
  forall_congr' fun θ ↦ invStruct_ulift_iff (Z.map θ.op σ)

/-- The equivalence core commutes with the universe lift of simplicial sets, for any target
universe. -/
def uliftEquivalenceCoreIso (Z : SSet.{u}) :
    (equivalenceCore ((SSet.uliftFunctor.{v, u}).obj Z) : SSet.{max u v}) ≅
      (SSet.uliftFunctor.{v, u}).obj (equivalenceCore Z : SSet.{u}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun σ ↦ ULift.up ⟨ULift.down σ.1, (mem_equivalenceCore_uliftFunctor_iff _).1 σ.2⟩
      invFun := fun σ ↦ ⟨ULift.up (ULift.down σ).1,
        (mem_equivalenceCore_uliftFunctor_iff _).2 (ULift.down σ).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

@[reassoc]
theorem uliftEquivalenceCoreIso_hom_ι (Z : SSet.{u}) :
    (uliftEquivalenceCoreIso Z).hom ≫ (SSet.uliftFunctor.{v, u}).map (equivalenceCore Z).ι =
      (equivalenceCore ((SSet.uliftFunctor.{v, u}).obj Z)).ι :=
  rfl

end ULift

/-! ### Definition 3.0.0.1 and Remark 3.0.0.5 -/

/-- The simplicial category `Cat∞^Δ` of HTT Definition 3.0.0.1. Its objects are the small
quasicategories, those in `SSet.{u}`, forming a type in `Type (u + 1)`. Its hom object from
`C` to `D` is the sharp mapping space of the lifts `C↑, D↑` in `SSet.{u + 1}` with their natural
markings. This is the enrichment that `ambientOppositeQuasicategories` dualizes. The hom object
is the largest Kan complex in `Fun(C↑, D↑)` (`catInfinity.range_homInclusion`) and is
isomorphic to the lift of the largest Kan complex in `Fun(C, D)`
(`catInfinity.homIsoULiftEquivalenceCore`). -/
abbrev catInfinitySimplicial : SmallSimplicialCategory.{u + 1} :=
  EnrichedCat.of SSet.{u + 1} SmallQuasicategory.{u}

/-- The ∞-category `Cat∞` of small ∞-categories (HTT Definition 3.0.0.1): the simplicial nerve
of `catInfinitySimplicial`. It is a simplicial set in `SSet.{u + 1}`, like `spaces.{u}`. -/
abbrev catInfinity : SSet.{u + 1} := simplicialNerveFunctor.obj catInfinitySimplicial.{u}

/-- The ∞-category of ∞-categories that are not necessarily small (HTT Remark 3.0.0.5): the
same construction one universe up, on the quasicategories in `SSet.{u + 1}`. It lies in
`SSet.{u + 2}`, like `largeSpaces.{u}`. -/
abbrev largeCatInfinity : SSet.{u + 2} := catInfinity.{u + 1}

namespace catInfinity

/-- The universe lift of a small quasicategory to `SSet.{u + 1}`, where the hom objects of
`catInfinitySimplicial` are computed. -/
protected abbrev lift (C : SmallQuasicategory.{u}) : SSet.{u + 1} :=
  (SSet.uliftFunctor.{u + 1, u}).obj C.1

instance (C : SmallQuasicategory.{u}) : (catInfinity.lift C).Quasicategory :=
  (quasicategory_ulift_iff C.1).2 C.2

/-- The functor quasicategory `Fun(C↑, D↑)` of the lifted objects. -/
abbrev funSpace (C D : SmallQuasicategory.{u}) : SSet.{u + 1} :=
  (ihom (catInfinity.lift C)).obj (catInfinity.lift D)

instance (C D : SmallQuasicategory.{u}) : (funSpace C D).Quasicategory := quasicategory_ihom _ _

/-- The inclusion of the hom object `Map♯(C↑♮, D↑♮)` of `catInfinitySimplicial` into the
functor quasicategory `Fun(C↑, D↑)`. -/
def homInclusion (C D : SmallQuasicategory.{u}) : (C ⟶[SSet.{u + 1}] D) ⟶ funSpace C D :=
  (MarkedSSet.sharpMap (smallQuasicategoryMarkedValue C) (smallQuasicategoryMarkedValue D)).ι ≫
    (MarkedSSet.ihomSubcomplex (smallQuasicategoryMarkedValue C)
      (smallQuasicategoryMarkedValue D)).ι

instance (C D : SmallQuasicategory.{u}) : Mono (homInclusion C D) := by
  unfold homInclusion
  -- `infer_instance` and `mono_comp _ _` both fail to unify the middle object here, so the
  -- instance `Mono A.ι` for subcomplexes is named explicitly. Its name is generated by Lean
  -- and may need updating after a Mathlib bump.
  exact @mono_comp _ _ _ _ _ _ (Subcomplex.instMonoι _) _ (Subcomplex.instMonoι _)

private theorem mem_equivalenceCore_map {A B : SSet.{u}} (f : A ⟶ B) {n : SimplexCategoryᵒᵖ}
    {a : A.obj n} (ha : a ∈ (equivalenceCore A).obj n) : f.app n a ∈ (equivalenceCore B).obj n :=
  ((equivalenceCoreMap f).app n ⟨a, ha⟩).2

/-- HTT Definition 3.0.0.1(2): the image of the hom object in `Fun(C↑, D↑)` is the equivalence
core. Over the point, the transported mapping spaces of `MarkedMappingSpaces` identify the
sharp mapping space with the equivalence core of the flat one, and the flat mapping space is
all of `Fun(C↑, D↑)`. -/
theorem range_homInclusion (C D : SmallQuasicategory.{u}) :
    Subcomplex.range (homInclusion C D) = equivalenceCore (funSpace C D) := by
  let X := MarkedSSet.naturalOverPoint (catInfinity.lift C)
  let Y := MarkedSSet.naturalOverPoint (catInfinity.lift D)
  have hcore : MarkedSSet.sharpMapOver X Y =
      equivalenceCore (MarkedSSet.flatMapOver X Y : SSet.{u + 1}) :=
    MarkedSSet.sharpMapOver_natural_eq_equivalenceCore X
      (MarkedSSet.isCartesianFibration_toPoint (catInfinity.lift D))
  have hpre := MarkedSSet.sharpMapOver_eq_preimage X Y
  have htop := MarkedSSet.flatMapOver_eq_top_of_isTerminal stdSimplex.isTerminalObj₀ X Y
  let e := MarkedSSet.flatMapOverPointIso (catInfinity.lift C) (catInfinity.lift D)
  have he := MarkedSSet.flatMapOverPointIso_hom (catInfinity.lift C) (catInfinity.lift D)
  ext n τ
  constructor
  · rintro ⟨σ, rfl⟩
    let ρ : (MarkedSSet.flatMapOver X Y : SSet.{u + 1}).obj n :=
      ⟨σ.1, by rw [htop]; trivial⟩
    have hρ : ρ ∈ (MarkedSSet.sharpMapOver X Y).obj n := by
      rw [hpre]
      exact σ.2
    rw [hcore] at hρ
    have := mem_equivalenceCore_map e.hom hρ
    rw [he] at this
    change (MarkedSSet.ihomSubcomplex _ _).ι.app n σ.1 ∈ _
    exact this
  · intro hτ
    have hρ := mem_equivalenceCore_map e.inv hτ
    rw [← hcore, hpre] at hρ
    refine ⟨⟨_, hρ⟩, ?_⟩
    have h := congrArg (fun g ↦ g.app n τ) e.inv_hom_id
    rw [he] at h
    change (MarkedSSet.ihomSubcomplex _ _).ι.app n ((MarkedSSet.flatMapOver X Y).ι.app n
      (e.inv.app n τ)) = τ
    exact h

/-- HTT Definition 3.0.0.1(2): the image of the hom object is the largest simplicial subset of
`Fun(C↑, D↑)` that is a Kan complex. -/
theorem isGreatest_range_homInclusion (C D : SmallQuasicategory.{u}) :
    IsGreatest {A | KanComplex (Subcomplex.toSSet A)} (Subcomplex.range (homInclusion C D)) := by
  rw [range_homInclusion]
  exact isGreatest_kanSubcomplex_equivalenceCore _

/-- The hom object of `catInfinitySimplicial` is isomorphic over `Fun(C↑, D↑)` to its
equivalence core. -/
def homIsoEquivalenceCore (C D : SmallQuasicategory.{u}) :
    (C ⟶[SSet.{u + 1}] D) ≅ (equivalenceCore (funSpace C D) : SSet.{u + 1}) :=
  asIso (Subcomplex.toRange (homInclusion C D)) ≪≫ Subcomplex.eqToIso (range_homInclusion C D)

@[reassoc]
theorem homIsoEquivalenceCore_hom_ι (C D : SmallQuasicategory.{u}) :
    (homIsoEquivalenceCore C D).hom ≫ (equivalenceCore (funSpace C D)).ι = homInclusion C D :=
  rfl

@[reassoc]
theorem homIsoEquivalenceCore_inv_homInclusion (C D : SmallQuasicategory.{u}) :
    (homIsoEquivalenceCore C D).inv ≫ homInclusion C D = (equivalenceCore (funSpace C D)).ι := by
  rw [Iso.inv_comp_eq, homIsoEquivalenceCore_hom_ι]

/-- HTT Definition 3.0.0.1(2) with small mapping spaces: the hom object from `C` to `D` is the
universe lift of the equivalence core of the functor quasicategory `Fun(C, D)` in `SSet.{u}`.
The comparison uses the isomorphism `Fun(C, D)↑ ≅ Fun(C↑, D↑)`
(`simplicialULiftExpComparison`). -/
def homIsoULiftEquivalenceCore (C D : SmallQuasicategory.{u}) :
    (C ⟶[SSet.{u + 1}] D) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u}) :=
  homIsoEquivalenceCore C D ≪≫
    equivalenceCoreFunctor.mapIso (@asIso _ _ _ _ (simplicialULiftExpComparison.{u, u + 1} C.1 D.1)
      (isIso_simplicialULiftExpComparison.{u, u + 1} C.1 D.1)).symm ≪≫
    uliftEquivalenceCoreIso _

/-- The small form of the hom object is compatible with the inclusions into
`Fun(C, D)↑ ≅ Fun(C↑, D↑)`. -/
theorem homIsoULiftEquivalenceCore_hom_comp (C D : SmallQuasicategory.{u}) :
    (homIsoULiftEquivalenceCore C D).hom ≫
      (SSet.uliftFunctor.{u + 1, u}).map (equivalenceCore ((ihom C.1).obj D.1)).ι ≫
        simplicialULiftExpComparison.{u, u + 1} C.1 D.1 = homInclusion C D := by
  have := isIso_simplicialULiftExpComparison.{u, u + 1} C.1 D.1
  let φ := simplicialULiftExpComparison.{u, u + 1} C.1 D.1
  change (homIsoEquivalenceCore C D).hom ≫ equivalenceCoreMap (inv φ) ≫
    (uliftEquivalenceCoreIso _).hom ≫
      (SSet.uliftFunctor.{u + 1, u}).map (equivalenceCore ((ihom C.1).obj D.1)).ι ≫ φ = _
  rw [uliftEquivalenceCoreIso_hom_ι_assoc, equivalenceCoreMap_ι_assoc, IsIso.inv_hom_id,
    Category.comp_id, homIsoEquivalenceCore_hom_ι]

/-! ### Remark 3.0.0.3 -/

/-- HTT Remark 3.0.0.3: the hom objects of `catInfinitySimplicial` are Kan complexes. They are
the hom objects of `ambientOppositeQuasicategories` with source and target exchanged. -/
instance kanComplex_hom (C D : SmallQuasicategory.{u}) : (C ⟶[SSet.{u + 1}] D).KanComplex :=
  ambientOppositeQuasicategories_kanComplex (op D) (op C)

/-- HTT Remark 3.0.0.3: `Cat∞` is a quasicategory, by Proposition 1.1.5.10. -/
instance quasicategory : catInfinity.{u}.Quasicategory :=
  @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} SmallQuasicategory.{u}) _ _
    kanComplex_hom

/-! ### Remark 3.0.0.2 -/

/-- HTT Remark 3.0.0.2: composition in `catInfinitySimplicial` is strictly associative. This is
the associativity axiom of its `EnrichedCategory` structure, restated for the ledger. -/
theorem eComp_assoc (B C D E : SmallQuasicategory.{u}) :
    (α_ _ _ _).inv ≫ eComp SSet.{u + 1} B C D ▷ _ ≫ eComp SSet.{u + 1} B D E =
      _ ◁ eComp SSet.{u + 1} C D E ≫ eComp SSet.{u + 1} B C E :=
  e_assoc SSet.{u + 1} B C D E

/-- Enriched composition is the composition of internal homs on `Fun(C↑, D↑)`. -/
theorem eComp_homInclusion (C D E : SmallQuasicategory.{u}) :
    eComp SSet.{u + 1} C D E ≫ homInclusion C E =
      (homInclusion C D ⊗ₘ homInclusion D E) ≫
        MonoidalClosed.comp (catInfinity.lift C) (catInfinity.lift D) (catInfinity.lift E) :=
  MarkedSSet.sharpEnrichment_comp _ _ _

/-- The enriched identity is the identity of the internal hom. -/
theorem eId_homInclusion (C : SmallQuasicategory.{u}) :
    eId SSet.{u + 1} C ≫ homInclusion C C = MonoidalClosed.id (catInfinity.lift C) :=
  MarkedSSet.sharpEnrichment_id _

/-- Maps of simplicial sets `C ⟶ D` are the points of the hom object from `C` to `D`. A map
is sent to its lift, as a point of `Fun(C↑, D↑)`. Every such point lies in the equivalence
core, since the point is a Kan complex. -/
def homPointEquiv (C D : SmallQuasicategory.{u}) :
    (C.1 ⟶ D.1) ≃ (𝟙_ SSet.{u + 1} ⟶ (C ⟶[SSet.{u + 1}] D)) :=
  (fullyFaithfulSSetULift.{u, u + 1}.homEquiv (X := C.1) (Y := D.1)).trans
    ((curryHomEquiv' (X := catInfinity.lift C) (Y := catInfinity.lift D)).trans
    ((@equivalenceCoreLiftEquiv _ (funSpace C D) (kanComplex_const PUnit)).symm.trans
      ((Iso.refl _).homCongr (homIsoEquivalenceCore C D).symm)))

@[reassoc]
theorem homPointEquiv_homInclusion {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    homPointEquiv C D f ≫ homInclusion C D = curry' ((SSet.uliftFunctor.{u + 1, u}).map f) := by
  simp only [homPointEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.symm_hom,
    Category.id_comp, Category.assoc, homIsoEquivalenceCore_inv_homInclusion,
    curryHomEquiv'_apply, Functor.FullyFaithful.homEquiv_apply]
  exact (@equivalenceCoreLiftEquiv _ (funSpace C D) (kanComplex_const PUnit)).apply_symm_apply _

/-- HTT Remark 3.0.0.2: enriched composition of points is composition of maps of simplicial
sets. This is the composition axiom of an enriched ordinary category. -/
theorem homPointEquiv_comp {C D E : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) (g : D.1 ⟶ E.1) :
    homPointEquiv C E (f ≫ g) = (λ_ _).inv ≫ (homPointEquiv C D f ⊗ₘ homPointEquiv D E g) ≫
      eComp SSet.{u + 1} C D E := by
  rw [← cancel_mono (homInclusion C E), Category.assoc, Category.assoc, eComp_homInclusion,
    tensorHom_comp_tensorHom_assoc, homPointEquiv_homInclusion, homPointEquiv_homInclusion,
    homPointEquiv_homInclusion, CategoryTheory.Functor.map_comp, curry'_comp]

/-- The enriched identity is the point given by the identity map. -/
theorem homPointEquiv_id (C : SmallQuasicategory.{u}) :
    homPointEquiv C C (𝟙 C.1) = eId SSet.{u + 1} C := by
  rw [← cancel_mono (homInclusion C C), homPointEquiv_homInclusion, eId_homInclusion,
    CategoryTheory.Functor.map_id, curry'_id]

/-- The vertices of the hom object from `C` to `D` are the maps `C ⟶ D`. -/
def homVertexEquiv (C D : SmallQuasicategory.{u}) :
    (C ⟶[SSet.{u + 1}] D) _⦋0⦌ ≃ (C.1 ⟶ D.1) :=
  (SSet.unitHomEquiv _).symm.trans (homPointEquiv C D).symm

/-- Enriched composition of the vertices of two maps is the vertex of the composite map. -/
theorem homVertexEquiv_symm_comp {C D E : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1)
    (g : D.1 ⟶ E.1) :
    (eComp SSet.{u + 1} C D E).app (op ⦋0⦌)
        ((homVertexEquiv C D).symm f, (homVertexEquiv D E).symm g) =
      (homVertexEquiv C E).symm (f ≫ g) := by
  change _ = SSet.unitHomEquiv _ (homPointEquiv C E (f ≫ g))
  rw [homPointEquiv_comp]
  rfl

/-- The inclusion into `Fun(C↑, D↑)` sends a vertex of the hom object to the lift of the
corresponding map. -/
theorem homInclusion_app_vertex {C D : SmallQuasicategory.{u}} (v : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    (homInclusion C D).app _ v =
      SSet.unitHomEquiv _ (curry' ((SSet.uliftFunctor.{u + 1, u}).map (homVertexEquiv C D v))) := by
  rw [← homPointEquiv_homInclusion, homVertexEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  change _ = (homInclusion C D).app _ (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm v))
  rw [Equiv.apply_symm_apply]

/-! ### Remark 3.0.0.4 -/

/-- HTT Remark 3.0.0.4: the vertices of `Cat∞` are the small quasicategories. -/
def vertexEquiv : catInfinity.{u} _⦋0⦌ ≃ SmallQuasicategory.{u} :=
  coherentNerveVertexEquiv catInfinitySimplicial.{u}

/-- HTT Remark 3.0.0.4: the edges of `Cat∞` from `C` to `D` are the maps of simplicial sets
`C ⟶ D`, that is, the functors. -/
def edgeEquiv (C D : SmallQuasicategory.{u}) :
    CoherentNerveEdge (show catInfinitySimplicial.{u} from C) D ≃ (C.1 ⟶ D.1) :=
  (coherentNerveEdgeEquiv _ _).trans (homVertexEquiv C D)

/-- HTT Remark 3.0.0.4: an edge of `Fun(C↑, D↑)`, a natural transformation, lies in the hom
object exactly when it is invertible in the homotopy category. Non-invertible natural
transformations are not edges of the hom objects. -/
theorem edge_mem_range_homInclusion_iff (C D : SmallQuasicategory.{u})
    {F G : funSpace C D _⦋0⦌} (e : Edge F G) :
    e.edge ∈ (Subcomplex.range (homInclusion C D)).obj (op ⦋1⦌) ↔
      IsIso (HomotopyCategory.homMk e) := by
  rw [range_homInclusion]
  exact edge_mem_equivalenceCore_iff_isIso_homMk e

/-! ### The ambient opposite -/

/-- The opposite of `Cat∞` is the nerve `ambientOppositeCatInfinity` of the ambient opposite
category of naturally marked small quasicategories used in HTT §3.3.2. The two simplicial
categories are opposite enrichments of the same enrichment, so this is the nerve-opposite
isomorphism. -/
def oppositeIso : catInfinity.{u}.op ≅ ambientOppositeCatInfinity.{u} :=
  simplicialNerveOppositeIso (ForgetEnrichment SSet.{u + 1} SmallQuasicategory.{u})

/-- On vertices, `oppositeIso` sends a small quasicategory `C` to `op C`. -/
theorem oppositeIso_vertex (x : catInfinity.{u} _⦋0⦌) :
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (oppositeIso.{u}.hom.app (op ⦋0⦌) (opObjEquiv.symm x)) = op (vertexEquiv x) := by
  rw [coherentNerveVertexEquiv_eval]
  refine Eq.trans ?_
    (congrArg op (coherentNerveVertexEquiv_eval (C := catInfinitySimplicial.{u}) x)).symm
  rfl

end catInfinity

/-- A consistency check for the universe reading of Remark 3.0.0.5, as for `not_small_spaces`
(Remark 1.2.16.4); the remark itself only fixes notation. The vertices of `Cat∞` do not form a
`u`-small type, because every type in `Type u` is the vertex type of a constant simplicial set,
which is a Kan complex and hence a small quasicategory. -/
theorem not_small_catInfinity : ¬ Small.{u} (catInfinity.{u} _⦋0⦌) := by
  intro h
  have hs : Function.Surjective fun x : catInfinity.{u} _⦋0⦌ ↦ (catInfinity.vertexEquiv x).1 _⦋0⦌ :=
    fun A ↦ ⟨catInfinity.vertexEquiv.symm
      ⟨(SimplicialObject.const (Type u)).obj A, inferInstance⟩, by simp⟩
  exact not_small_type.{u, u} (small_of_surjective hs)

/-- `catInfinity.{u}` is not isomorphic to the lift of a simplicial set in `SSet.{u}`. -/
theorem not_exists_iso_uliftFunctor_catInfinity :
    ¬ ∃ X : SSet.{u}, Nonempty (catInfinity.{u} ≅ (SSet.uliftFunctor.{u + 1, u}).obj X) := by
  rintro ⟨X, ⟨e⟩⟩
  exact not_small_catInfinity.{u} (Small.mk' ((e.app (op ⦋0⦌)).toEquiv.trans Equiv.ulift))

/-- A consistency check for the universe reading of Remark 3.0.0.5: the vertices of
`largeCatInfinity.{u}` do not form a `(u + 1)`-small type, whereas `catInfinity.{u}` lies in
`SSet.{u + 1}`. -/
theorem not_small_largeCatInfinity : ¬ Small.{u + 1} (largeCatInfinity.{u} _⦋0⦌) :=
  not_small_catInfinity.{u + 1}

end

end HigherToposTheory
