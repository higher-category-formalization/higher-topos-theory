module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedDiagramTensorCofibrations
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedObjectFirstPresentation
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCocompleteness
public import HigherToposTheory.Chapter3.EnrichedModel.PairHoms
public import HigherToposTheory.Chapter3.TransfiniteCoproducts
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Pullback and left Kan extension along cofibrations of enriched categories

[HTT Proposition A.3.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=891),
April 9, 2017, printed p. 873.

Let `V` be a monoidal model category satisfying the excellence hypotheses (locally
presentable, monoidal closed, right-tensor adjoints / braided, every object cofibrant,
pushout-product for cofibrations, and a small generating set of cofibrations `g`), and
let `f : C ⟶ D` be a cofibration of small `V`-enriched categories in the A.3.2.4 model
structure. Then:
1. For every combinatorial `V`-enriched model category `A`, the pullback functor
   `restriction A f : A^D ⥤ A^C` preserves projective cofibrations.
2. For every projectively cofibrant object `F : V^C`, the left Kan extension unit
   `F ⟶ f^* f_! F` is a projective cofibration.

## Proof structure

1. Using `EnrichedModel.ObjectFirst.objectFirst_presentation`, factor `f = old f ≫ remaining f`
   where `old f : C ⟶ adjoined f` adjoins the missing objects of `D` and `remaining f` is a
   retract under `adjoined f` (with identity left leg) of a `RelativeCellComplex` built from
   the walking-arrow hom generators `homCell g`.
2. For `old f`, explicit right and left adjoints (extending by `⊤_ A` and `⊥_ V`) give (1)
   and an isomorphism unit for (2).
3. For a single walking-arrow pushout, `EnrichedDiagramTensorCofibrations` establishes (2)
   from HTT Lemma A.3.3.10.
4. For any well-ordered chain of bijective-on-objects enriched functors, filtered colimits in
   `EnrichedCat V` (`PairHoms.objectCoconeColimit`, `PairHoms.pairHoms_colimit`) commute with
   the restricted left Kan extension monad `f^* f_!`. Transfinite induction together with the
   `(2) ⇒ (1)` step from `EnrichedDiagramTensorCofibrations` propagates (2) through
   `TransfiniteCoproduct.singleCellRefinementOfPushout` (each `AttachCells` step) and through
   the `RelativeCellComplex`.
5. Retracts under a fixed source preserve (2); `(2) ⇒ (1)` yields (1) for `remaining f`;
   composing `old f ≫ remaining f = f` completes both (1) and (2).
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.EnrichedModel.FilteredEnrichedColimits
open HigherToposTheory.EnrichedModel.FilteredRepresentatives

universe w u a h

namespace HigherToposTheory.EnrichedModel

attribute [local instance] enrichedCategory

/-! ### Section 1: Restriction natural isomorphisms, composition, and retracts -/

section RestrictionBasics

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

/-- Restriction along a composition of enriched functors agrees canonically with
iterated restriction. -/
def restrictionCompIso (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A]
    {C D E : Type w} [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]
    (f : EnrichedFunctor V C D) (g : EnrichedFunctor V D E) :
    restriction A g ⋙ restriction A f ≅ restriction A (f.comp V g) :=
  NatIso.ofComponents
    (fun H ↦ isoOfOrdinaryComponents (fun _ ↦ Iso.refl _) (fun x y ↦ by
      change (f.map x y ≫ g.map (f.obj x) (f.obj y) ≫ H.toEnrichedFunctor.map _ _) ≫
          eHomWhiskerLeft V _ (𝟙 _) =
        ((f.map x y ≫ g.map (f.obj x) (f.obj y)) ≫ H.toEnrichedFunctor.map _ _) ≫
          eHomWhiskerRight V (𝟙 _) _
      rw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id, Category.comp_id,
        Category.assoc]))
    (fun α ↦ by
      apply ordinaryComponent_ext
      intro x
      simp only [Functor.comp_map, component_comp, restriction_map_component,
        component_isoOfOrdinaryComponents_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl)

@[simp]
theorem component_restrictionCompIso_hom (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A]
    {C D E : Type w} [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]
    (f : EnrichedFunctor V C D) (g : EnrichedFunctor V D E)
    (H : EnrichedFunctorCategory V E A) (x : C) :
    component ((restrictionCompIso A f g).hom.app H) x = 𝟙 _ := by
  simp only [restrictionCompIso, NatIso.ofComponents_hom_app,
    component_isoOfOrdinaryComponents_hom, Iso.refl_hom]

@[simp]
theorem component_restrictionCompIso_inv (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A]
    {C D E : Type w} [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]
    (f : EnrichedFunctor V C D) (g : EnrichedFunctor V D E)
    (H : EnrichedFunctorCategory V E A) (x : C) :
    component ((restrictionCompIso A f g).inv.app H) x = 𝟙 _ := by
  simp only [restrictionCompIso, NatIso.ofComponents_inv_app,
    component_isoOfOrdinaryComponents_inv, Iso.refl_inv]
  rfl

/-- Restriction along equal enriched functors yields naturally isomorphic functors. -/
def restrictionEqIso (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A]
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    {f g : EnrichedFunctor V C D} (heq : f = g) :
    restriction A f ≅ restriction A g :=
  eqToIso (congrArg (restriction A) heq)

/-- Restriction along the identity enriched functor is naturally isomorphic to the identity. -/
def restrictionIdIso (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A]
    {C : Type w} [EnrichedCategory V C] :
    restriction A (EnrichedFunctor.id V C) ≅ 𝟭 (EnrichedFunctorCategory V C A) :=
  NatIso.ofComponents
    (fun H ↦ isoOfOrdinaryComponents (fun _ ↦ Iso.refl _) (fun x y ↦ by
      change (𝟙 _ ≫ H.toEnrichedFunctor.map x y) ≫ eHomWhiskerLeft V _ (𝟙 _) =
        H.toEnrichedFunctor.map x y ≫ eHomWhiskerRight V (𝟙 _) _
      rw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id, Category.comp_id,
        Category.id_comp]))
    (fun α ↦ by
      apply ordinaryComponent_ext
      intro x
      simp only [Functor.id_map, component_comp, restriction_map_component,
        component_isoOfOrdinaryComponents_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl)

/-- Restriction along a composition `f ≫ g = h` in `EnrichedCat V`. -/
def restrictionCompEqIso (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A]
    {C D E : EnrichedCat.{w, u, w} V}
    {f : C ⟶ D} {g : D ⟶ E} {h : C ⟶ E} (hfgh : f ≫ g = h) :
    restriction A g ⋙ restriction A f ≅ restriction A h :=
  restrictionCompIso A f g ≪≫ restrictionEqIso A hfgh

@[simp]
theorem component_restrictionCompEqIso_hom_rfl (A : Type a) [Category.{h} A]
    [EnrichedOrdinaryCategory V A] {C D E : EnrichedCat.{w, u, w} V}
    (f : C ⟶ D) (g : D ⟶ E) (H : EnrichedFunctorCategory V E A) (x : C) :
    component ((restrictionCompEqIso A (f := f) (g := g) (h := f ≫ g) rfl).hom.app H) x = 𝟙 _ := by
  simp only [restrictionCompEqIso, restrictionEqIso, Iso.trans_hom, eqToIso_refl, Iso.refl_hom,
    Category.comp_id, component_restrictionCompIso_hom]

variable [MonoidalClosed V] [ModelCategory V]

/-- Statement `(2)` of HTT Proposition A.3.3.9 for an enriched functor `f : C ⟶ D`:
for any left adjoint `L` to `restriction V f` and any projectively cofibrant `F : V^C`,
the unit `F ⟶ (restriction V f).obj (L.obj F)` is a projective cofibration. -/
def HasProjectiveUnit {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    (f : EnrichedFunctor V C D) : Prop :=
  ∀ (L : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V)
    (adj : L ⊣ restriction V f) (F : EnrichedFunctorCategory V C V),
    IsProjectivelyCofibrant F →
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V) (adj.unit.app F)

/-- `HasProjectiveUnit f` holds as soon as it holds for one chosen left adjoint to
`restriction V f`, by uniqueness of left adjoints. -/
theorem hasProjectiveUnit_of_adjunction {C D : Type w} [EnrichedCategory V C]
    [EnrichedCategory V D] {f : EnrichedFunctor V C D}
    {L₀ : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adj₀ : L₀ ⊣ restriction V f)
    (h : ∀ F : EnrichedFunctorCategory V C V, IsProjectivelyCofibrant F →
      EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V) (adj₀.unit.app F)) :
    HasProjectiveUnit f := by
  intro L adj F hF
  let e : L₀ ≅ L := adj₀.leftAdjointUniq adj
  have hunit : adj₀.unit.app F ≫ (restriction V f).map (e.hom.app F) = adj.unit.app F := by
    have hnat := Adjunction.unit_leftAdjointUniq_hom_app adj₀ adj F
    exact hnat
  let ea : Arrow.mk (adj₀.unit.app F) ≅ Arrow.mk (adj.unit.app F) :=
    Arrow.isoMk (Iso.refl F) ((restriction V f).mapIso (e.app F)) (by
      change 𝟙 F ≫ adj.unit.app F = adj₀.unit.app F ≫ (restriction V f).map (e.hom.app F)
      rw [Category.id_comp, hunit])
  exact ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)).arrow_mk_iso_iff
    ea).1 (h F hF)

/-- Any isomorphism in `EnrichedCat V` induces an equivalence of diagram categories. -/
def restrictionEquivalenceOfIso (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory V A]
    {C D : EnrichedCat.{w, u, w} V} (f : C ⟶ D) [IsIso f] :
    EnrichedFunctorCategory V C A ≌ EnrichedFunctorCategory V D A :=
  CategoryTheory.Equivalence.mk (restriction A (inv f)) (restriction A f)
    (restrictionCompEqIso A (IsIso.hom_inv_id f) ≪≫ restrictionIdIso A).symm
    (restrictionCompEqIso A (IsIso.inv_hom_id f) ≪≫ restrictionIdIso A)

/-- Any isomorphism in `EnrichedCat V` satisfies `HasProjectiveUnit`. -/
theorem hasProjectiveUnit_of_isIso {C D : EnrichedCat.{w, u, w} V} (f : C ⟶ D) [IsIso f] :
    HasProjectiveUnit f := by
  let eqv := restrictionEquivalenceOfIso V f
  refine hasProjectiveUnit_of_adjunction eqv.toAdjunction (fun F _ ↦ ?_)
  exact (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)).of_isIso _

/-- `HasProjectiveUnit` is invariant under precomposition and postcomposition by isomorphisms,
i.e., under arrow isomorphisms in `EnrichedCat V`. -/
theorem hasProjectiveUnit_of_arrowIso {C₁ D₁ C₂ D₂ : EnrichedCat.{w, u, w} V}
    [HasInitial (EnrichedFunctorCategory V C₂ V)]
    {f₁ : C₁ ⟶ D₁} {f₂ : C₂ ⟶ D₂} (e : Arrow.mk f₁ ≅ Arrow.mk f₂)
    (hf₁ : HasProjectiveUnit f₁)
    {L₁ : EnrichedFunctorCategory V C₁ V ⥤ EnrichedFunctorCategory V D₁ V}
    (adj₁ : L₁ ⊣ restriction V f₁) : HasProjectiveUnit f₂ := by
  let eC : C₁ ≅ C₂ := Arrow.leftFunc.mapIso e
  let eD : D₁ ≅ D₂ := Arrow.rightFunc.mapIso e
  have hw' : eC.inv ≫ f₁ ≫ eD.hom = f₂ := by
    have h1 : eC.hom ≫ f₂ = f₁ ≫ eD.hom := e.hom.w
    rw [← h1, Iso.inv_hom_id_assoc]
  -- Step 1: `f₁ ≫ eD.hom` has projective unit since `eD.hom` is an iso
  let eqD := restrictionEquivalenceOfIso V eD.hom
  let adj1D : (L₁ ⋙ eqD.functor) ⊣ restriction V (f₁ ≫ eD.hom) :=
    (adj₁.comp eqD.toAdjunction).ofNatIsoRight (restrictionCompIso V f₁ eD.hom)
  have h1D : HasProjectiveUnit (f₁ ≫ eD.hom) := by
    refine hasProjectiveUnit_of_adjunction adj1D (fun F hF ↦ ?_)
    have hunit : adj1D.unit.app F =
        adj₁.unit.app F ≫ (restriction V f₁).map (eqD.toAdjunction.unit.app (L₁.obj F)) ≫
          (restrictionCompIso V f₁ eD.hom).hom.app _ := by
      simp [adj1D, Adjunction.ofNatIsoRight, Adjunction.comp, Category.assoc]
    rw [hunit]
    exact MorphismProperty.comp_mem _ _ _ (hf₁ L₁ adj₁ F hF)
      (MorphismProperty.comp_mem _ _ _
        ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C₁) (A := V)).of_isIso _)
        ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C₁) (A := V)).of_isIso _))
  -- Step 2: `eC.inv ≫ (f₁ ≫ eD.hom) = f₂` has projective unit since `eC.inv` is an iso
  let eqC := restrictionEquivalenceOfIso V eC.inv
  let adj2 : (eqC.functor ⋙ L₁ ⋙ eqD.functor) ⊣ restriction V f₂ :=
    (eqC.toAdjunction.comp adj1D).ofNatIsoRight (restrictionCompEqIso V hw')
  refine hasProjectiveUnit_of_adjunction adj2 (fun F hF ↦ ?_)
  have hF1 : IsProjectivelyCofibrant (eqC.functor.obj F) :=
    leftAdjoint_preserves_isProjectivelyCofibrant eC.inv eqC.toAdjunction hF
  have hU1 : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C₁) (A := V)
      (adj1D.unit.app (eqC.functor.obj F)) := h1D _ adj1D _ hF1
  have hU2 : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C₂) (A := V)
      (eqC.inverse.map (adj1D.unit.app (eqC.functor.obj F))) :=
    leftAdjoint_preserves_projectiveCofibrations (inv eC.inv) eqC.symm.toAdjunction hU1
  have hunit : adj2.unit.app F =
      eqC.toAdjunction.unit.app F ≫
        eqC.inverse.map (adj1D.unit.app (eqC.functor.obj F)) ≫
        (restrictionCompEqIso V hw').hom.app _ := by
    simp [adj2, Adjunction.ofNatIsoRight, Adjunction.comp, Category.assoc]
  rw [hunit]
  exact MorphismProperty.comp_mem _ _ _
    ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C₂) (A := V)).of_isIso _)
    (MorphismProperty.comp_mem _ _ _ hU2
      ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C₂) (A := V)).of_isIso _))

/-- Composition lemma for `HasProjectiveUnit`: if `restriction V f` preserves projective
cofibrations and both `f` and `g` satisfy `HasProjectiveUnit`, then `f ≫ g` satisfies
`HasProjectiveUnit`. -/
theorem hasProjectiveUnit_comp
    {C D E : EnrichedCat.{w, u, w} V} [HasInitial (EnrichedFunctorCategory V C V)]
    (f : C ⟶ D) (g : D ⟶ E)
    (hf_res : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D) (A := V) ≤
      (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)).inverseImage
        (restriction V f))
    (hf : HasProjectiveUnit f) (hg : HasProjectiveUnit g)
    {Lf : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adjf : Lf ⊣ restriction V f)
    {Lg : EnrichedFunctorCategory V D V ⥤ EnrichedFunctorCategory V E V}
    (adjg : Lg ⊣ restriction V g) :
    HasProjectiveUnit (f ≫ g) := by
  let adjfg : (Lf ⋙ Lg) ⊣ restriction V (f ≫ g) :=
    (adjf.comp adjg).ofNatIsoRight (restrictionCompIso V f g)
  refine hasProjectiveUnit_of_adjunction adjfg (fun F hF ↦ ?_)
  have h1 : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)
      (adjf.unit.app F) := hf Lf adjf F hF
  have hLf : IsProjectivelyCofibrant (Lf.obj F) :=
    leftAdjoint_preserves_isProjectivelyCofibrant f adjf hF
  have h2 : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D) (A := V)
      (adjg.unit.app (Lf.obj F)) := hg Lg adjg (Lf.obj F) hLf
  have h3 : EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)
      ((restriction V f).map (adjg.unit.app (Lf.obj F))) := hf_res _ h2
  have hunit : adjfg.unit.app F =
      adjf.unit.app F ≫ (restriction V f).map (adjg.unit.app (Lf.obj F)) ≫
        (restrictionCompIso V f g).hom.app (Lg.obj (Lf.obj F)) := by
    simp [adjfg, Adjunction.ofNatIsoRight, Adjunction.comp, Category.assoc]
  rw [hunit]
  exact MorphismProperty.comp_mem _ _ _ h1 (MorphismProperty.comp_mem _ _ _ h3
    ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)).of_isIso _))

/-- Retract under a fixed source preserves `HasProjectiveUnit`: if `g ≫ i = k`, `k ≫ p = g`,
and `i ≫ p = 𝟙 D`, then `HasProjectiveUnit k → HasProjectiveUnit g`. -/
theorem hasProjectiveUnit_retract_idLeft
    {C D E : EnrichedCat.{w, u, w} V} {g : C ⟶ D} {k : C ⟶ E}
    (i : D ⟶ E) (p : E ⟶ D) (hgi : g ≫ i = k) (hkp : k ≫ p = g) (hip : i ≫ p = 𝟙 D)
    {Lg : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V D V}
    (adjg : Lg ⊣ restriction V g)
    {Lk : EnrichedFunctorCategory V C V ⥤ EnrichedFunctorCategory V E V}
    (adjk : Lk ⊣ restriction V k)
    (hk : HasProjectiveUnit k) : HasProjectiveUnit g := by
  refine hasProjectiveUnit_of_adjunction adjg (fun F hF ↦ ?_)
  let egi : restriction V i ⋙ restriction V g ≅ restriction V k := restrictionCompEqIso V hgi
  let ekp : restriction V p ⋙ restriction V k ≅ restriction V g := restrictionCompEqIso V hkp
  let eip : restriction V p ⋙ restriction V i ≅ 𝟭 _ :=
    restrictionCompEqIso V hip ≪≫ restrictionIdIso V
  let b : Lg.obj F ⟶ (restriction V i).obj (Lk.obj F) :=
    (adjg.homEquiv F _).symm (adjk.unit.app F ≫ egi.inv.app (Lk.obj F))
  let a : Lk.obj F ⟶ (restriction V p).obj (Lg.obj F) :=
    (adjk.homEquiv F _).symm (adjg.unit.app F ≫ ekp.inv.app (Lg.obj F))
  let u : (restriction V g).obj (Lg.obj F) ⟶ (restriction V k).obj (Lk.obj F) :=
    (restriction V g).map b ≫ egi.hom.app (Lk.obj F)
  let v : (restriction V k).obj (Lk.obj F) ⟶ (restriction V g).obj (Lg.obj F) :=
    (restriction V k).map a ≫ ekp.hom.app (Lg.obj F)
  have hu : adjg.unit.app F ≫ u = adjk.unit.app F := by
    dsimp only [u, b]
    rw [← Category.assoc]
    erw [← adjg.homEquiv_unit, Equiv.apply_symm_apply]
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  have hv : adjk.unit.app F ≫ v = adjg.unit.app F := by
    dsimp only [v, a]
    rw [← Category.assoc]
    erw [← adjk.homEquiv_unit, Equiv.apply_symm_apply]
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  have hcomp_eq : (restriction V g).map (b ≫ (restriction V i).map a ≫ eip.hom.app (Lg.obj F)) =
      u ≫ v := by
    apply ordinaryComponent_ext
    intro x
    simp only [u, v, (restriction V g).map_comp, component_comp, restriction_map_component]
    have hegi_hom : component (egi.hom.app (Lk.obj F)) x =
        eqToHom (congrArg (Lk.obj F).toEnrichedFunctor.obj
          (congrArg (fun t : C ⟶ E ↦ t.obj x) hgi)) := by
      cases hgi
      simp only [egi, restrictionCompEqIso, restrictionEqIso, Iso.trans_hom, eqToIso_refl,
        Iso.refl_hom, Category.comp_id, component_restrictionCompIso_hom, eqToHom_refl]
      rfl
    have hekp_hom : component (ekp.hom.app (Lg.obj F)) x =
        eqToHom (congrArg (Lg.obj F).toEnrichedFunctor.obj
          (congrArg (fun t : C ⟶ D ↦ t.obj x) hkp)) := by
      cases hkp
      simp only [ekp, restrictionCompEqIso, restrictionEqIso, Iso.trans_hom, eqToIso_refl,
        Iso.refl_hom, Category.comp_id, component_restrictionCompIso_hom, eqToHom_refl]
      rfl
    have heip_hom : component (eip.hom.app (Lg.obj F)) (g.obj x) =
        eqToHom (congrArg (Lg.obj F).toEnrichedFunctor.obj
          (congrArg (fun t : D ⟶ D ↦ t.obj (g.obj x)) hip)) := by
      have h1 : ∀ (q : D ⟶ D) (hq : q = 𝟙 D),
          component ((restrictionEqIso V hq ≪≫ restrictionIdIso V).hom.app (Lg.obj F)) (g.obj x) =
            eqToHom (congrArg (Lg.obj F).toEnrichedFunctor.obj
              (congrArg (fun t : D ⟶ D ↦ t.obj (g.obj x)) hq)) := by
        rintro _ rfl
        simp only [restrictionEqIso, restrictionIdIso, Iso.trans_hom, eqToIso_refl, Iso.refl_hom,
          Category.id_comp, NatIso.ofComponents_hom_app, component_isoOfOrdinaryComponents_hom,
          eqToHom_refl]
        rfl
      have h2 := h1 (i ≫ p) hip
      simpa only [eip, restrictionCompEqIso, Iso.trans_hom, NatTrans.comp_app, component_comp,
        component_restrictionCompIso_hom, Category.id_comp] using h2
    rw [hegi_hom, hekp_hom, heip_hom, Category.assoc]
    congr 1
    have hkx : i.obj (g.obj x) = k.obj x := congrArg (fun t : C ⟶ E ↦ t.obj x) hgi
    have hpx : p.obj (k.obj x) = g.obj x := congrArg (fun t : C ⟶ D ↦ t.obj x) hkp
    have haux : ∀ (y₁ y₂ : E) (hy : y₁ = y₂) (hp1 : p.obj y₂ = g.obj x) (hp2 : p.obj y₁ = g.obj x),
        eqToHom (congrArg (Lk.obj F).toEnrichedFunctor.obj hy) ≫
          component a y₂ ≫ eqToHom (congrArg (Lg.obj F).toEnrichedFunctor.obj hp1) =
        component a y₁ ≫ eqToHom (congrArg (Lg.obj F).toEnrichedFunctor.obj hp2) := by
      rintro y _ rfl _ _
      simp
    exact (haux (i.obj (g.obj x)) (k.obj x) hkx hpx
      (congrArg (fun t : D ⟶ D ↦ t.obj (g.obj x)) hip)).symm
  have hba : b ≫ (restriction V i).map a ≫ eip.hom.app (Lg.obj F) = 𝟙 (Lg.obj F) := by
    apply (adjg.homEquiv F (Lg.obj F)).injective
    rw [adjg.homEquiv_unit, adjg.homEquiv_unit, (restriction V g).map_id, hcomp_eq,
      ← Category.assoc, hu, hv]
    exact (Category.comp_id _).symm
  have huv : u ≫ v = 𝟙 ((restriction V g).obj (Lg.obj F)) := by
    rw [← hcomp_eq, hba, (restriction V g).map_id]
  let ret : RetractArrow (adjg.unit.app F) (adjk.unit.app F) :=
    { i := Arrow.homMk (𝟙 F) u (by simp [hu])
      r := Arrow.homMk (𝟙 F) v (by simp [hv])
      retract := by
        apply Arrow.hom_ext
        · exact Category.id_comp _
        · exact huv }
  exact (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)).of_retract
    ret (hk Lk adjk F hF)

end RestrictionBasics

/-! ### Section 2: Filtered colimit of left Kan extensions along a bijective-on-objects chain -/

section FilteredChainLeftKan

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  [IsLocallyPresentable.{w} V]

private theorem adj_unit_map_homEquiv_symm {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X : C} {Y : D} (g : X ⟶ R.obj Y) :
    adj.unit.app X ≫ R.map ((adj.homEquiv X Y).symm g) = g :=
  (adj.homEquiv_unit X Y _).symm.trans (Equiv.apply_symm_apply _ _)

omit [MonoidalClosed V] in
private theorem bijective_obj_of_chainColimit
    [∀ Z : V, PreservesColimitsOfSize.{w, w} (tensorLeft Z)]
    [∀ Z : V, PreservesColimitsOfSize.{w, w} (tensorRight Z)]
    {J : Type w} [LinearOrder J] [OrderBot J]
    {D : J ⥤ EnrichedCat.{w, u, w} V} (S : Cocone D) (hS : IsColimit S)
    (hBij : ∀ j : J, Function.Bijective (D.map (homOfLE (bot_le : (⊥ : J) ≤ j))).obj) :
    Function.Bijective (S.ι.app ⊥).obj := by
  have hO := objectCoconeColimit S hS
  have hSw (j : J) (x : D.obj ⊥) :
      (S.ι.app j).obj ((D.map (homOfLE (bot_le : (⊥ : J) ≤ j))).obj x) = (S.ι.app ⊥).obj x :=
    congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj x) (S.w (homOfLE (bot_le : (⊥ : J) ≤ j)))
  refine ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨j, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' hO (i := ⊥) x y).1 hxy
    have hu_eq : u = homOfLE (bot_le : (⊥ : J) ≤ j) := Subsingleton.elim _ _
    rw [hu_eq] at hu
    exact (hBij j).1 hu
  · intro y
    obtain ⟨j, z, _, hz, _⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ hO y y
    obtain ⟨x, rfl⟩ := (hBij j).2 z
    exact ⟨x, (hSw j x).symm.trans hz⟩

section ChainColimitConstruction

variable (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint)
  {J : Type w} [LinearOrder J] [OrderBot J]
  {D : J ⥤ EnrichedCat.{w, u, w} V} (S : Cocone D) (hS : IsColimit S)
  (hBij : ∀ j : J, Function.Bijective (D.map (homOfLE (bot_le : (⊥ : J) ≤ j))).obj)
  (F : EnrichedFunctorCategory V (D.obj ⊥) V)

private abbrev chainMap (D : J ⥤ EnrichedCat.{w, u, w} V) (j : J) : D.obj ⊥ ⟶ D.obj j :=
  D.map (homOfLE (bot_le : (⊥ : J) ≤ j))

omit [MonoidalClosed V] [IsLocallyPresentable.{w} V] in
private theorem chainMap_comp (D : J ⥤ EnrichedCat.{w, u, w} V) {j k : J} (u : j ⟶ k) :
    chainMap D j ≫ D.map u = chainMap D k := by
  rw [← D.map_comp]
  rfl

omit [MonoidalClosed V] [IsLocallyPresentable.{w} V] in
private theorem chainMap_cocone (S : Cocone D) (j : J) :
    chainMap D j ≫ S.ι.app j = S.ι.app ⊥ :=
  S.w (homOfLE (bot_le : (⊥ : J) ≤ j))

/-- The diagram of hom objects `f_j x ⟶[V] f_j y` along a chain `D : J ⥤ EnrichedCat V`. -/
private def chainHomDiagram (D : J ⥤ EnrichedCat.{w, u, w} V) (x y : D.obj ⊥) : J ⥤ V where
  obj j := (chainMap D j).obj x ⟶[V] (chainMap D j).obj y
  map {j k} u := mapHom (D.map u)
    (congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj x) (chainMap_comp D u))
    (congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj y) (chainMap_comp D u))
  map_id j := by
    have haux : ∀ (m : D.obj j ⟶ D.obj j) (hm : m = 𝟙 (D.obj j))
        (hx : m.obj ((chainMap D j).obj x) = (chainMap D j).obj x)
        (hy : m.obj ((chainMap D j).obj y) = (chainMap D j).obj y),
        mapHom m hx hy = 𝟙 ((chainMap D j).obj x ⟶[V] (chainMap D j).obj y) := by
      rintro _ rfl _ _
      exact mapHom_rfl (𝟙 (D.obj j)) _ _
    exact haux (D.map (𝟙 j)) (D.map_id j) _ _
  map_comp {i j k} u v := by
    have := mapHom_comp (D.map_comp u v).symm
      (congrArg (fun t : D.obj ⊥ ⟶ D.obj j ↦ t.obj x) (chainMap_comp D u))
      (congrArg (fun t : D.obj ⊥ ⟶ D.obj j ↦ t.obj y) (chainMap_comp D u))
      (congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj x) (chainMap_comp D v))
      (congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj y) (chainMap_comp D v))
      (congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj x) (chainMap_comp D (u ≫ v)))
      (congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj y) (chainMap_comp D (u ≫ v)))
    exact this.symm

/-- The cocone of hom objects `f_j x ⟶[V] f_j y` into `(S.ι.app ⊥) x ⟶[V] (S.ι.app ⊥) y`. -/
private def chainHomCocone (S : Cocone D) (x y : D.obj ⊥) :
    Cocone (chainHomDiagram D x y) where
  pt := (S.ι.app ⊥).obj x ⟶[V] (S.ι.app ⊥).obj y
  ι :=
    { app j := mapHom (S.ι.app j)
        (congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj x) (chainMap_cocone S j))
        (congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj y) (chainMap_cocone S j))
      naturality {j k} u := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
          chainHomDiagram]
        exact mapHom_comp (S.w u) _ _ _ _ _ _ }

/-- By `pairHoms_colimit` and the equivalence `J ≌ Under (⊥ : J)`,
`chainHomCocone S x y` is a colimit cocone in `V`. -/
private def isColimit_chainHomCocone
    [∀ Z : V, PreservesColimitsOfSize.{w, w} (tensorLeft Z)]
    [∀ Z : V, PreservesColimitsOfSize.{w, w} (tensorRight Z)]
    (S : Cocone D) (hS : IsColimit S) (x y : D.obj ⊥) :
    IsColimit (chainHomCocone S x y) := by
  have hP := pairHoms_colimit hS (⊥ : J) x y
  let toUnder : J ⥤ Under (⊥ : J) :=
    { obj j := Under.mk (homOfLE (bot_le : (⊥ : J) ≤ j))
      map {j k} u := Under.homMk u (Subsingleton.elim _ _)
      map_id _ := Under.UnderMorphism.ext rfl
      map_comp _ _ := Under.UnderMorphism.ext rfl }
  let eqv : J ≌ Under (⊥ : J) :=
    CategoryTheory.Equivalence.mk toUnder (Under.forget ⊥)
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp [toUnder]))
      (NatIso.ofComponents
        (fun u ↦ Under.isoMk (Iso.refl u.right) (Subsingleton.elim _ _))
        (fun f ↦ Under.UnderMorphism.ext (by simp [toUnder])))
  have hWhisk := IsColimit.whiskerEquivalence hP eqv
  let diagU := toUnder ⋙ pointedTail (B := pairs) (D := D) (i := ⊥) (x, y) ⋙ pairHoms
  let eDiag : diagU ≅ chainHomDiagram D x y :=
    NatIso.ofComponents (fun j ↦ Iso.refl _) (fun {j k} u ↦ by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl)
  refine (IsColimit.equivOfNatIsoOfIso eDiag _ (chainHomCocone S x y)
    (Cocone.ext (Iso.refl _) (fun j ↦ ?_))).1 hWhisk
  change (𝟙 _ ≫ _) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- Chosen left Kan extension along `chainMap D j` using `selfEnrichedTensors` and
`selfEnrichedCotensors hR`. -/
private abbrev stageL (j : J) :
    EnrichedFunctorCategory V (D.obj ⊥) V ⥤ EnrichedFunctorCategory V (D.obj j) V :=
  extensionLeft (selfEnrichedTensors (V := V)) (selfEnrichedCotensors hR) (chainMap D j)

private abbrev stageAdj (j : J) : stageL hR (D := D) j ⊣ restriction V (chainMap D j) :=
  extensionLeftAdjunction (selfEnrichedTensors (V := V)) (selfEnrichedCotensors hR) (chainMap D j)

private abbrev topL :
    EnrichedFunctorCategory V (D.obj ⊥) V ⥤ EnrichedFunctorCategory V S.pt V :=
  extensionLeft (selfEnrichedTensors (V := V)) (selfEnrichedCotensors hR) (S.ι.app ⊥)

private abbrev topAdj : topL hR S ⊣ restriction V (S.ι.app ⊥) :=
  extensionLeftAdjunction (selfEnrichedTensors (V := V)) (selfEnrichedCotensors hR) (S.ι.app ⊥)

/-- Canonical transition map `L_j F ⟶ (D.map u)^* (L_k F)` induced by `adj_j`. -/
private def stageTrans {j k : J} (u : j ⟶ k) :
    (stageL hR (D := D) j).obj F ⟶ (restriction V (D.map u)).obj ((stageL hR (D := D) k).obj F) :=
  ((stageAdj hR (D := D) j).homEquiv F _).symm
    ((stageAdj hR (D := D) k).unit.app F ≫
      (restrictionCompEqIso V (chainMap_comp D u)).inv.app ((stageL hR (D := D) k).obj F))

/-- Canonical cocone transition map `L_j F ⟶ (S.ι.app j)^* (L_top F)`. -/
private def stageCoconeTrans (j : J) :
    (stageL hR (D := D) j).obj F ⟶ (restriction V (S.ι.app j)).obj ((topL hR S).obj F) :=
  ((stageAdj hR (D := D) j).homEquiv F _).symm
    ((topAdj hR S).unit.app F ≫
      (restrictionCompEqIso V (chainMap_cocone S j)).inv.app ((topL hR S).obj F))

private theorem stageTrans_unit {j k : J} (u : j ⟶ k) :
    (stageAdj hR (D := D) j).unit.app F ≫
      (restriction V (chainMap D j)).map (stageTrans hR F u) ≫
      (restrictionCompEqIso V (chainMap_comp D u)).hom.app ((stageL hR (D := D) k).obj F) =
    (stageAdj hR (D := D) k).unit.app F := by
  dsimp only [stageTrans]
  rw [← Category.assoc, adj_unit_map_homEquiv_symm, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

private theorem stageCoconeTrans_unit (j : J) :
    (stageAdj hR (D := D) j).unit.app F ≫
      (restriction V (chainMap D j)).map (stageCoconeTrans hR S F j) ≫
      (restrictionCompEqIso V (chainMap_cocone S j)).hom.app ((topL hR S).obj F) =
    (topAdj hR S).unit.app F := by
  dsimp only [stageCoconeTrans]
  rw [← Category.assoc, adj_unit_map_homEquiv_symm, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

omit [IsLocallyPresentable.{w} V] in
/-- Helper: component of `(restrictionCompEqIso V hfgh).hom.app H` at `x` is `eqToHom`. -/
private theorem component_restrictionCompEqIso_hom
    {C₁ C₂ C₃ : EnrichedCat.{w, u, w} V} {f : C₁ ⟶ C₂} {g : C₂ ⟶ C₃} {h : C₁ ⟶ C₃}
    (hfgh : f ≫ g = h) (H : EnrichedFunctorCategory V C₃ V) (x : C₁) :
    component ((restrictionCompEqIso V hfgh).hom.app H) x =
      eqToHom (congrArg H.toEnrichedFunctor.obj (congrArg (fun t : C₁ ⟶ C₃ ↦ t.obj x) hfgh)) := by
  cases hfgh
  simp only [restrictionCompEqIso, restrictionEqIso, Iso.trans_hom, eqToIso_refl, Iso.refl_hom,
    Category.comp_id, component_restrictionCompIso_hom, eqToHom_refl]
  rfl

omit [IsLocallyPresentable.{w} V] in
private theorem component_restrictionCompEqIso_inv
    {C₁ C₂ C₃ : EnrichedCat.{w, u, w} V} {f : C₁ ⟶ C₂} {g : C₂ ⟶ C₃} {h : C₁ ⟶ C₃}
    (hfgh : f ≫ g = h) (H : EnrichedFunctorCategory V C₃ V) (x : C₁) :
    component ((restrictionCompEqIso V hfgh).inv.app H) x =
      eqToHom (congrArg H.toEnrichedFunctor.obj
        (congrArg (fun t : C₁ ⟶ C₃ ↦ t.obj x) hfgh).symm) := by
  cases hfgh
  simp only [restrictionCompEqIso, restrictionEqIso, Iso.trans_inv, eqToIso_refl, Iso.refl_inv,
    NatTrans.comp_app, NatTrans.id_app, component_comp, component_restrictionCompIso_inv,
    eqToHom_refl]
  exact (congrArg (· ≫ _) (component_id _ x)).trans (Category.id_comp _)

omit [IsLocallyPresentable.{w} V] in
private theorem component_restrictionEqIdIso_inv
    {C : EnrichedCat.{w, u, w} V} {m : C ⟶ C} (hm : m = 𝟙 C)
    (H : EnrichedFunctorCategory V C V) (z : C) :
    component ((restrictionEqIso V hm ≪≫ restrictionIdIso V).inv.app H) z =
      eqToHom (congrArg H.toEnrichedFunctor.obj
        (congrArg (fun t : C ⟶ C ↦ t.obj z) hm).symm) := by
  cases hm
  simp only [restrictionEqIso, restrictionIdIso, Iso.trans_inv, eqToIso_refl, Iso.refl_inv,
    Category.comp_id, NatIso.ofComponents_inv_app, component_isoOfOrdinaryComponents_inv,
    eqToHom_refl]
  rfl

/-- The diagram `j ↦ (chainMap D j)^* ((stageL j).obj F)` in `V^{D.obj ⊥}`. -/
private def chainLeftKanDiagram : J ⥤ EnrichedFunctorCategory V (D.obj ⊥) V where
  obj j := (restriction V (chainMap D j)).obj ((stageL hR (D := D) j).obj F)
  map {j k} u :=
    (restriction V (chainMap D j)).map (stageTrans hR F u) ≫
      (restrictionCompEqIso V (chainMap_comp D u)).hom.app ((stageL hR (D := D) k).obj F)
  map_id j := by
    have hst : stageTrans hR F (𝟙 j) =
        ((restrictionEqIso V (D.map_id j) ≪≫ restrictionIdIso V).inv.app
          ((stageL hR (D := D) j).obj F)) := by
      apply ((stageAdj hR (D := D) j).homEquiv F _).injective
      rw [(stageAdj hR (D := D) j).homEquiv_unit, (stageAdj hR (D := D) j).homEquiv_unit]
      dsimp only [stageTrans]
      rw [adj_unit_map_homEquiv_symm]
      apply ordinaryComponent_ext
      intro x
      simp only [component_comp, restriction_map_component, component_restrictionCompEqIso_inv,
        component_restrictionEqIdIso_inv]
    apply ordinaryComponent_ext
    intro x
    rw [hst]
    simp only [component_comp, restriction_map_component, component_restrictionCompEqIso_hom,
      component_restrictionEqIdIso_inv, component_id, eqToHom_trans, eqToHom_refl]
  map_comp {i j k} u v := by
    have hst : stageTrans hR F (u ≫ v) =
        stageTrans hR F u ≫
          (restriction V (D.map u)).map (stageTrans hR F v) ≫
          (restrictionCompEqIso V (D.map_comp u v).symm).hom.app ((stageL hR (D := D) k).obj F) := by
      apply ((stageAdj hR (D := D) i).homEquiv F _).injective
      rw [(stageAdj hR (D := D) i).homEquiv_unit, (stageAdj hR (D := D) i).homEquiv_unit]
      dsimp only [stageTrans]
      rw [adj_unit_map_homEquiv_symm]
      apply ordinaryComponent_ext
      intro x
      have hu := congrArg (fun m ↦ component m x) (stageTrans_unit hR F u)
      have hv := congrArg (fun m ↦ component m x) (stageTrans_unit hR F v)
      simp only [(restriction V (chainMap D i)).map_comp, component_comp,
        restriction_map_component, component_restrictionCompEqIso_hom,
        component_restrictionCompEqIso_inv] at hu hv ⊢
      have h1 : (D.map u).obj ((chainMap D i).obj x) = (chainMap D j).obj x :=
        congrArg (fun t : D.obj ⊥ ⟶ D.obj j ↦ t.obj x) (chainMap_comp D u)
      have h2 : (D.map v).obj ((chainMap D j).obj x) = (chainMap D k).obj x :=
        congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj x) (chainMap_comp D v)
      have h3 : (D.map (u ≫ v)).obj ((chainMap D i).obj x) = (chainMap D k).obj x :=
        congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj x) (chainMap_comp D (u ≫ v))
      have htr : ∀ (z₁ z₂ : D.obj j) (hz : z₁ = z₂)
          (p1 : (D.map v).obj z₁ = (D.map (u ≫ v)).obj ((chainMap D i).obj x))
          (p2 : (D.map v).obj z₂ = (chainMap D k).obj x),
          component (stageTrans hR F v) z₁ ≫
            eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj p1) =
          eqToHom (congrArg ((stageL hR (D := D) j).obj F).toEnrichedFunctor.obj hz) ≫
            component (stageTrans hR F v) z₂ ≫
            eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj p2) ≫
            eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj h3.symm) := by
        rintro z _ rfl p1 p2
        simp only [eqToHom_refl, Category.id_comp, eqToHom_trans]
      change component ((stageAdj hR (D := D) k).unit.app F) x ≫ _ =
        component ((stageAdj hR (D := D) i).unit.app F) x ≫
          component (stageTrans hR F u) ((chainMap D i).obj x) ≫
          component (stageTrans hR F v) ((D.map u).obj ((chainMap D i).obj x)) ≫ _
      have h4 : (D.map v).obj ((D.map u).obj ((chainMap D i).obj x)) =
          (D.map (u ≫ v)).obj ((chainMap D i).obj x) :=
        congrArg (fun t : D.obj i ⟶ D.obj k ↦ t.obj ((chainMap D i).obj x)) (D.map_comp u v).symm
      rw [htr _ _ h1 h4 h2]
      calc component ((stageAdj hR (D := D) k).unit.app F) x ≫ _
          = (component ((stageAdj hR (D := D) j).unit.app F) x ≫
              component (stageTrans hR F v) ((chainMap D j).obj x) ≫ _) ≫ _ := by rw [hv]
        _ = ((component ((stageAdj hR (D := D) i).unit.app F) x ≫
              component (stageTrans hR F u) ((chainMap D i).obj x) ≫ _) ≫
              component (stageTrans hR F v) ((chainMap D j).obj x) ≫ _) ≫ _ := by rw [hu]
        _ = _ := by simp only [Category.assoc]
    apply ordinaryComponent_ext
    intro x
    rw [hst]
    simp only [(restriction V (chainMap D i)).map_comp, component_comp,
      restriction_map_component, component_restrictionCompEqIso_hom]
    have h1 : (D.map u).obj ((chainMap D i).obj x) = (chainMap D j).obj x :=
      congrArg (fun t : D.obj ⊥ ⟶ D.obj j ↦ t.obj x) (chainMap_comp D u)
    have h2 : (D.map v).obj ((chainMap D j).obj x) = (chainMap D k).obj x :=
      congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj x) (chainMap_comp D v)
    have h3 : (D.map (u ≫ v)).obj ((chainMap D i).obj x) = (chainMap D k).obj x :=
      congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj x) (chainMap_comp D (u ≫ v))
    have h4 : (D.map v).obj ((D.map u).obj ((chainMap D i).obj x)) =
        (D.map (u ≫ v)).obj ((chainMap D i).obj x) :=
      congrArg (fun t : D.obj i ⟶ D.obj k ↦ t.obj ((chainMap D i).obj x)) (D.map_comp u v).symm
    have htr : ∀ (z₁ z₂ : D.obj j) (hz : z₁ = z₂)
        (p1 : (D.map v).obj z₁ = (D.map (u ≫ v)).obj ((chainMap D i).obj x))
        (p2 : (D.map (u ≫ v)).obj ((chainMap D i).obj x) = (chainMap D k).obj x)
        (p3 : (D.map v).obj z₂ = (chainMap D k).obj x),
        component (stageTrans hR F v) z₁ ≫
          eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj p1) ≫
          eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj p2) =
        eqToHom (congrArg ((stageL hR (D := D) j).obj F).toEnrichedFunctor.obj hz) ≫
          component (stageTrans hR F v) z₂ ≫
          eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj p3) := by
      rintro z _ rfl p1 p2 p3
      simp only [eqToHom_refl, Category.id_comp, eqToHom_trans]
    rw [Category.assoc, Category.assoc, htr _ _ h1 h4 h3 h2]
    simp only [Category.assoc]

/-- The cocone over `chainLeftKanDiagram` with point `(S.ι.app ⊥)^* ((topL S).obj F)`. -/
private def chainLeftKanCocone : Cocone (chainLeftKanDiagram hR (D := D) F) where
  pt := (restriction V (S.ι.app ⊥)).obj ((topL hR S).obj F)
  ι :=
    { app j :=
        (restriction V (chainMap D j)).map (stageCoconeTrans hR S F j) ≫
          (restrictionCompEqIso V (chainMap_cocone S j)).hom.app ((topL hR S).obj F)
      naturality {j k} u := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
          chainLeftKanDiagram]
        have hst : stageCoconeTrans hR S F j =
            stageTrans hR F u ≫
              (restriction V (D.map u)).map (stageCoconeTrans hR S F k) ≫
              (restrictionCompEqIso V (S.w u)).hom.app ((topL hR S).obj F) := by
          apply ((stageAdj hR (D := D) j).homEquiv F _).injective
          rw [(stageAdj hR (D := D) j).homEquiv_unit, (stageAdj hR (D := D) j).homEquiv_unit]
          dsimp only [stageCoconeTrans]
          rw [adj_unit_map_homEquiv_symm]
          apply ordinaryComponent_ext
          intro x
          have hu := congrArg (fun m ↦ component m x) (stageTrans_unit hR F u)
          have hk := congrArg (fun m ↦ component m x) (stageCoconeTrans_unit hR S F k)
          simp only [(restriction V (chainMap D j)).map_comp, component_comp,
            restriction_map_component, component_restrictionCompEqIso_hom,
            component_restrictionCompEqIso_inv] at hu hk ⊢
          have h1 : (D.map u).obj ((chainMap D j).obj x) = (chainMap D k).obj x :=
            congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj x) (chainMap_comp D u)
          have h2 : (S.ι.app k).obj ((chainMap D k).obj x) = (S.ι.app ⊥).obj x :=
            congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj x) (chainMap_cocone S k)
          have h3 : (S.ι.app j).obj ((chainMap D j).obj x) = (S.ι.app ⊥).obj x :=
            congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj x) (chainMap_cocone S j)
          have htr : ∀ (z₁ z₂ : D.obj k) (hz : z₁ = z₂)
              (p1 : (S.ι.app k).obj z₁ = (S.ι.app j).obj ((chainMap D j).obj x))
              (p2 : (S.ι.app k).obj z₂ = (S.ι.app ⊥).obj x),
              component (stageCoconeTrans hR S F k) z₁ ≫
                eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj p1) =
              eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj hz) ≫
                component (stageCoconeTrans hR S F k) z₂ ≫
                eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj p2) ≫
                eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj h3.symm) := by
            rintro z _ rfl p1 p2
            simp only [eqToHom_refl, Category.id_comp, eqToHom_trans]
          change component ((topAdj hR S).unit.app F) x ≫ _ =
            component ((stageAdj hR (D := D) j).unit.app F) x ≫
              component (stageTrans hR F u) ((chainMap D j).obj x) ≫
              component (stageCoconeTrans hR S F k) ((D.map u).obj ((chainMap D j).obj x)) ≫ _
          have h4 : (S.ι.app k).obj ((D.map u).obj ((chainMap D j).obj x)) =
              (S.ι.app j).obj ((chainMap D j).obj x) :=
            congrArg (fun t : D.obj j ⟶ S.pt ↦ t.obj ((chainMap D j).obj x)) (S.w u)
          rw [htr _ _ h1 h4 h2]
          calc component ((topAdj hR S).unit.app F) x ≫ _
              = (component ((stageAdj hR (D := D) k).unit.app F) x ≫
                  component (stageCoconeTrans hR S F k) ((chainMap D k).obj x) ≫ _) ≫ _ := by
                rw [hk]
            _ = ((component ((stageAdj hR (D := D) j).unit.app F) x ≫
                  component (stageTrans hR F u) ((chainMap D j).obj x) ≫ _) ≫
                  component (stageCoconeTrans hR S F k) ((chainMap D k).obj x) ≫ _) ≫ _ := by
                rw [hu]
            _ = _ := by simp only [Category.assoc]
        apply ordinaryComponent_ext
        intro x
        rw [hst]
        simp only [(restriction V (chainMap D j)).map_comp, component_comp,
          restriction_map_component, component_restrictionCompEqIso_hom]
        have h1 : (D.map u).obj ((chainMap D j).obj x) = (chainMap D k).obj x :=
          congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj x) (chainMap_comp D u)
        have h2 : (S.ι.app k).obj ((chainMap D k).obj x) = (S.ι.app ⊥).obj x :=
          congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj x) (chainMap_cocone S k)
        have h3 : (S.ι.app j).obj ((chainMap D j).obj x) = (S.ι.app ⊥).obj x :=
          congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj x) (chainMap_cocone S j)
        have h4 : (S.ι.app k).obj ((D.map u).obj ((chainMap D j).obj x)) =
            (S.ι.app j).obj ((chainMap D j).obj x) :=
          congrArg (fun t : D.obj j ⟶ S.pt ↦ t.obj ((chainMap D j).obj x)) (S.w u)
        have htr : ∀ (z₁ z₂ : D.obj k) (hz : z₁ = z₂)
            (p1 : (S.ι.app k).obj z₁ = (S.ι.app j).obj ((chainMap D j).obj x))
            (p2 : (S.ι.app j).obj ((chainMap D j).obj x) = (S.ι.app ⊥).obj x)
            (p3 : (S.ι.app k).obj z₂ = (S.ι.app ⊥).obj x),
            component (stageCoconeTrans hR S F k) z₁ ≫
              eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj p1) ≫
              eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj p2) =
            eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj hz) ≫
              component (stageCoconeTrans hR S F k) z₂ ≫
              eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj p3) := by
          rintro z _ rfl p1 p2 p3
          simp only [eqToHom_refl, Category.id_comp, eqToHom_trans]
        simp only [Category.assoc]
        rw [htr _ _ h1 h4 h3 h2] }

/-- Key filtered-colimit lemma: along a chain `D : J ⥤ EnrichedCat V` of bijective-on-objects
enriched functors with colimit cocone `S`, the restricted left Kan extension `(S.ι.app ⊥)^* L_top F`
is the colimit of `(chainMap D j)^* L_j F` in `V^{D.obj ⊥}`. -/
private def isColimit_chainLeftKanCocone :
    IsColimit (chainLeftKanCocone hR S F) := by
  let (Z : V) : PreservesColimitsOfSize.{w, w} (tensorLeft Z) :=
    (ihom.adjunction Z).leftAdjoint_preservesColimits
  let (Z : V) : PreservesColimitsOfSize.{w, w} (tensorRight Z) :=
    letI := hR Z; (Adjunction.ofIsLeftAdjoint (tensorRight Z)).leftAdjoint_preservesColimits
  let S_V := selfEnrichedCotensors hR
  let : HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V (D.obj ⊥) V) :=
    EnrichedFunctorCategory.hasColimitsOfSize_of_cotensors S_V
  let G := chainLeftKanDiagram hR (D := D) F
  let cM : Cocone G := colimit.cocone G
  have hcM : IsColimit cM := colimit.isColimit G
  have hBijTop : Function.Bijective (S.ι.app ⊥).obj := bijective_obj_of_chainColimit S hS hBij
  let eObj : D.obj ⊥ ≃ S.pt := Equiv.ofBijective (S.ι.app ⊥).obj hBijTop
  -- Pointwise colimit cocones at every `x : D.obj ⊥`
  let Dx (x : D.obj ⊥) : J ⥤ V := G ⋙ evaluation x
  let cMx (x : D.obj ⊥) : Cocone (Dx x) := (evaluation x).mapCocone cM
  have hcMx (x : D.obj ⊥) : IsColimit (cMx x) := by
    let : PreservesColimitsOfSize.{w, w} (evaluation (V := V) (C := D.obj ⊥) (A := V) x) :=
      EnrichedFunctorCategory.evaluation_preservesColimitsOfSize S_V x
    exact isColimitOfPreserves (evaluation x) hcM
  let Mx (x : D.obj ⊥) : V := cM.pt.toEnrichedFunctor.obj x
  let Hxy (x y : D.obj ⊥) : J ⥤ V := chainHomDiagram D x y
  let cHxy (x y : D.obj ⊥) : Cocone (Hxy x y) := chainHomCocone S x y
  have hcHxy (x y : D.obj ⊥) : IsColimit (cHxy x y) := isColimit_chainHomCocone S hS x y
  -- Module action at stage `j`
  let actStage (j : J) (x y : D.obj ⊥) :
      (Dx x).obj j ⊗ (Hxy x y).obj j ⟶ (Dx y).obj j :=
    (WalkingRightModule.ofEnrichedDiagram ((stageL hR (D := D) j).obj F)).act
      ((chainMap D j).obj x) ((chainMap D j).obj y)
  -- Transition compatibility of `actStage` for `u : j ⟶ k`
  have hact_trans {j k : J} (u : j ⟶ k) (x y : D.obj ⊥) :
      ((Dx x).map u ⊗ₘ (Hxy x y).map u) ≫ actStage k x y =
        actStage j x y ≫ (Dx y).map u := by
    have hnat := (WalkingRightModule.enrichedNaturality_iff _ _ _
      ((chainMap D j).obj x) ((chainMap D j).obj y)).1
      (component_naturality (stageTrans hR F u) ((chainMap D j).obj x) ((chainMap D j).obj y))
    have hrest_act :
        (WalkingRightModule.ofEnrichedDiagram
          ((restriction V (D.map u)).obj ((stageL hR (D := D) k).obj F))).act
          ((chainMap D j).obj x) ((chainMap D j).obj y) =
        (((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj ((D.map u).obj ((chainMap D j).obj x)) ◁
          (D.map u).map ((chainMap D j).obj x) ((chainMap D j).obj y)) ≫
        (WalkingRightModule.ofEnrichedDiagram ((stageL hR (D := D) k).obj F)).act
          ((D.map u).obj ((chainMap D j).obj x)) ((D.map u).obj ((chainMap D j).obj y)) :=
      uncurry_natural_left _ _
    rw [hrest_act] at hnat
    have hdx (z : D.obj ⊥) : (Dx z).map u =
        component (stageTrans hR F u) ((chainMap D j).obj z) ≫
        eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj
          (congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj z) (chainMap_comp D u))) := by
      change component (G.map u) z = _
      simp only [G, chainLeftKanDiagram, component_comp, restriction_map_component,
        component_restrictionCompEqIso_hom]
    rw [hdx x, hdx y, tensorHom_def, Category.assoc]
    have h1 : (D.map u).obj ((chainMap D j).obj x) = (chainMap D k).obj x :=
      congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj x) (chainMap_comp D u)
    have h2 : (D.map u).obj ((chainMap D j).obj y) = (chainMap D k).obj y :=
      congrArg (fun t : D.obj ⊥ ⟶ D.obj k ↦ t.obj y) (chainMap_comp D u)
    have htr : ∀ (z₁ z₂ : D.obj k) (hz1 : (D.map u).obj ((chainMap D j).obj x) = z₁)
        (hz2 : (D.map u).obj ((chainMap D j).obj y) = z₂),
        ((eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj hz1) ▷
            ((chainMap D j).obj x ⟶[V] (chainMap D j).obj y)) ≫
          (((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj z₁ ◁
            mapHom (D.map u) hz1 hz2)) ≫
          (WalkingRightModule.ofEnrichedDiagram ((stageL hR (D := D) k).obj F)).act z₁ z₂ =
        (((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj ((D.map u).obj ((chainMap D j).obj x)) ◁
            (D.map u).map ((chainMap D j).obj x) ((chainMap D j).obj y)) ≫
          (WalkingRightModule.ofEnrichedDiagram ((stageL hR (D := D) k).obj F)).act
            ((D.map u).obj ((chainMap D j).obj x)) ((D.map u).obj ((chainMap D j).obj y)) ≫
          eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj hz2) := by
      rintro _ _ rfl rfl
      simp [mapHom_rfl]
    rw [comp_whiskerRight_assoc]
    change (component (stageTrans hR F u) ((chainMap D j).obj x) ▷ _) ≫
      (eqToHom _ ▷ _) ≫ (_ ◁ mapHom (D.map u) h1 h2) ≫ _ = _
    calc (component (stageTrans hR F u) ((chainMap D j).obj x) ▷ _) ≫
          (eqToHom _ ▷ _) ≫ (_ ◁ mapHom (D.map u) h1 h2) ≫ actStage k x y
        = (component (stageTrans hR F u) ((chainMap D j).obj x) ▷ _) ≫
            (((eqToHom _ ▷ _) ≫ (_ ◁ mapHom (D.map u) h1 h2)) ≫ actStage k x y) := by
          simp only [Category.assoc]
      _ = (component (stageTrans hR F u) ((chainMap D j).obj x) ▷ _) ≫
            (((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj
              ((D.map u).obj ((chainMap D j).obj x)) ◁
              (D.map u).map ((chainMap D j).obj x) ((chainMap D j).obj y)) ≫
            (WalkingRightModule.ofEnrichedDiagram ((stageL hR (D := D) k).obj F)).act
              ((D.map u).obj ((chainMap D j).obj x)) ((D.map u).obj ((chainMap D j).obj y)) ≫
            eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj h2) :=
          congrArg _ (htr _ _ h1 h2)
      _ = actStage j x y ≫ component (stageTrans hR F u) ((chainMap D j).obj y) ≫
            eqToHom (congrArg ((stageL hR (D := D) k).obj F).toEnrichedFunctor.obj h2) := by
          simpa only [Category.assoc] using congrArg (· ≫ eqToHom _) hnat
  -- Define `β (x y) j k : (Dx x).obj j ⊗ (Hxy x y).obj k ⟶ Mx y` using `m = max j k`
  let β (x y : D.obj ⊥) (j k : J) : (Dx x).obj j ⊗ (Hxy x y).obj k ⟶ Mx y :=
    ((Dx x).map (homOfLE (le_max_left j k)) ⊗ₘ (Hxy x y).map (homOfLE (le_max_right j k))) ≫
      actStage (max j k) x y ≫ (cMx y).ι.app (max j k)
  -- Key property: pushing from `m = max j k` to any `m' ≥ m` does not change `β`
  have hβ_push (x y : D.obj ⊥) (j k m : J) (hjm : j ≤ m) (hkm : k ≤ m) :
      ((Dx x).map (homOfLE hjm) ⊗ₘ (Hxy x y).map (homOfLE hkm)) ≫
        actStage m x y ≫ (cMx y).ι.app m = β x y j k := by
    let u : max j k ⟶ m := homOfLE (max_le hjm hkm)
    have h1 : (Dx x).map (homOfLE hjm) = (Dx x).map (homOfLE (le_max_left j k)) ≫ (Dx x).map u := by
      rw [← (Dx x).map_comp]; rfl
    have h2 : (Hxy x y).map (homOfLE hkm) =
        (Hxy x y).map (homOfLE (le_max_right j k)) ≫ (Hxy x y).map u := by
      rw [← (Hxy x y).map_comp]; rfl
    rw [h1, h2, ← tensorHom_comp_tensorHom_assoc]
    calc ((Dx x).map (homOfLE (le_max_left j k)) ⊗ₘ (Hxy x y).map (homOfLE (le_max_right j k))) ≫
          ((Dx x).map u ⊗ₘ (Hxy x y).map u) ≫ actStage m x y ≫ (cMx y).ι.app m
        = ((Dx x).map (homOfLE (le_max_left j k)) ⊗ₘ (Hxy x y).map (homOfLE (le_max_right j k))) ≫
            (actStage (max j k) x y ≫ (Dx y).map u) ≫ (cMx y).ι.app m := by
          congr 1
          rw [← Category.assoc, hact_trans u x y]
      _ = β x y j k := by
          rw [Category.assoc, (cMx y).w u]
  -- Assemble `α_j : (Dx x).obj j ⊗ ((S.ι.app ⊥).obj x ⟶[V] (S.ι.app ⊥).obj y) ⟶ Mx y`
  let α (x y : D.obj ⊥) (j : J) : (Dx x).obj j ⊗ (cHxy x y).pt ⟶ Mx y :=
    (isColimitOfPreserves (tensorLeft ((Dx x).obj j)) (hcHxy x y)).desc
      { pt := Mx y
        ι :=
          { app k := β x y j k
            naturality {k₁ k₂} v := by
              change ((Dx x).obj j ◁ (Hxy x y).map v) ≫ β x y j k₂ = β x y j k₁ ≫ 𝟙 _
              rw [Category.comp_id]
              let m := max j k₂
              have hm1 : k₁ ≤ m := (leOfHom v).trans (le_max_right j k₂)
              rw [← hβ_push x y j k₂ m (le_max_left j k₂) (le_max_right j k₂),
                ← hβ_push x y j k₁ m (le_max_left j k₂) hm1]
              have hcomp : ((Dx x).obj j ◁ (Hxy x y).map v) ≫
                  ((Dx x).map (homOfLE (le_max_left j k₂)) ⊗ₘ
                    (Hxy x y).map (homOfLE (le_max_right j k₂))) =
                  ((Dx x).map (homOfLE (le_max_left j k₂)) ⊗ₘ (Hxy x y).map (homOfLE hm1)) := by
                rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
                  ← (Hxy x y).map_comp]
                rfl
              rw [← Category.assoc, hcomp] } }
  have hα_fac (x y : D.obj ⊥) (j k : J) :
      ((Dx x).obj j ◁ (cHxy x y).ι.app k) ≫ α x y j = β x y j k :=
    (isColimitOfPreserves (tensorLeft ((Dx x).obj j)) (hcHxy x y)).fac _ k
  -- Assemble `actM x y : Mx x ⊗ ((S.ι.app ⊥).obj x ⟶[V] (S.ι.app ⊥).obj y) ⟶ Mx y`
  let actM (x y : D.obj ⊥) : Mx x ⊗ (cHxy x y).pt ⟶ Mx y :=
    (isColimitOfPreserves (tensorRight ((cHxy x y).pt)) (hcMx x)).desc
      { pt := Mx y
        ι :=
          { app j := α x y j
            naturality {j₁ j₂} u := by
              change ((Dx x).map u ▷ (cHxy x y).pt) ≫ α x y j₂ = α x y j₁ ≫ 𝟙 _
              rw [Category.comp_id]
              apply (isColimitOfPreserves (tensorLeft ((Dx x).obj j₁)) (hcHxy x y)).hom_ext
              intro k
              change ((Dx x).obj j₁ ◁ (cHxy x y).ι.app k) ≫ ((Dx x).map u ▷ (cHxy x y).pt) ≫
                  α x y j₂ = ((Dx x).obj j₁ ◁ (cHxy x y).ι.app k) ≫ α x y j₁
              erw [whisker_exchange_assoc, hα_fac, hα_fac]
              let m := max j₂ k
              have hm1 : j₁ ≤ m := (leOfHom u).trans (le_max_left j₂ k)
              rw [← hβ_push x y j₂ k m (le_max_left j₂ k) (le_max_right j₂ k),
                ← hβ_push x y j₁ k m hm1 (le_max_right j₂ k)]
              have hcomp : ((Dx x).map u ▷ (Hxy x y).obj k) ≫
                  ((Dx x).map (homOfLE (le_max_left j₂ k)) ⊗ₘ
                    (Hxy x y).map (homOfLE (le_max_right j₂ k))) =
                  ((Dx x).map (homOfLE hm1) ⊗ₘ (Hxy x y).map (homOfLE (le_max_right j₂ k))) := by
                rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
                  ← (Dx x).map_comp]
                rfl
              rw [← Category.assoc, hcomp] } }
  have hactM_fac (x y : D.obj ⊥) (j k : J) :
      ((cMx x).ι.app j ⊗ₘ (cHxy x y).ι.app k) ≫ actM x y = β x y j k := by
    have hfac : ((cMx x).ι.app j ▷ (cHxy x y).pt) ≫ actM x y = α x y j :=
      (isColimitOfPreserves (tensorRight ((cHxy x y).pt)) (hcMx x)).fac _ j
    rw [tensorHom_def', Category.assoc]
    change ((Dx x).obj j ◁ (cHxy x y).ι.app k) ≫ ((cMx x).ι.app j ▷ (cHxy x y).pt) ≫ actM x y = _
    rw [hfac]
    exact hα_fac x y j k
  have hactM_diag (x y : D.obj ⊥) (j : J) :
      ((cMx x).ι.app j ⊗ₘ (cHxy x y).ι.app j) ≫ actM x y = actStage j x y ≫ (cMx y).ι.app j := by
    rw [hactM_fac, ← hβ_push x y j j j le_rfl le_rfl]
    have h1 : (Dx x).map (homOfLE (le_refl j)) = 𝟙 _ := (Dx x).map_id j
    have h2 : (Hxy x y).map (homOfLE (le_refl j)) = 𝟙 _ := (Hxy x y).map_id j
    rw [h1, h2, id_tensorHom_id, Category.id_comp]
  -- Unit law for `actM` (in `WalkingRightModule` form)
  have hactM_unit (x : D.obj ⊥) :
      (Mx x ◁ eId V ((S.ι.app ⊥).obj x)) ≫ actM x x = (ρ_ (Mx x)).hom := by
    apply (isColimitOfPreserves (tensorRight (𝟙_ V)) (hcMx x)).hom_ext
    intro j
    have hid : eId V ((S.ι.app ⊥).obj x) =
        eId V ((chainMap D j).obj x) ≫ (cHxy x x).ι.app j :=
      (mapHom_id (S.ι.app j) _).symm
    change ((cMx x).ι.app j ▷ 𝟙_ V) ≫ (Mx x ◁ eId V ((S.ι.app ⊥).obj x)) ≫ actM x x =
      ((cMx x).ι.app j ▷ 𝟙_ V) ≫ (ρ_ (Mx x)).hom
    have hu := (WalkingRightModule.ofEnrichedDiagram ((stageL hR (D := D) j).obj F)).unit
      ((chainMap D j).obj x)
    calc ((cMx x).ι.app j ▷ 𝟙_ V) ≫ (Mx x ◁ eId V ((S.ι.app ⊥).obj x)) ≫ actM x x
        = ((Dx x).obj j ◁ eId V ((chainMap D j).obj x)) ≫
            ((cMx x).ι.app j ⊗ₘ (cHxy x x).ι.app j) ≫ actM x x := by
          rw [hid, whiskerLeft_comp_assoc]
          erw [← whisker_exchange_assoc, ← tensorHom_def_assoc]
      _ = (((Dx x).obj j ◁ eId V ((chainMap D j).obj x)) ≫ actStage j x x) ≫ (cMx x).ι.app j := by
          rw [hactM_diag, Category.assoc]
      _ = (ρ_ ((Dx x).obj j)).hom ≫ (cMx x).ι.app j := congrArg (· ≫ (cMx x).ι.app j) hu
      _ = ((cMx x).ι.app j ▷ 𝟙_ V) ≫ (ρ_ (Mx x)).hom := (rightUnitor_naturality _).symm
  -- Associativity law for `actM` (in `WalkingRightModule` form)
  have hactM_assoc (x y z : D.obj ⊥) :
      (α_ (Mx x) (cHxy x y).pt (cHxy y z).pt).hom ≫
          (Mx x ◁ eComp V ((S.ι.app ⊥).obj x) ((S.ι.app ⊥).obj y) ((S.ι.app ⊥).obj z)) ≫ actM x z =
        (actM x y ▷ (cHxy y z).pt) ≫ actM y z := by
    apply (cancel_epi (α_ (Mx x) (cHxy x y).pt (cHxy y z).pt).inv).1
    rw [Iso.inv_hom_id_assoc]
    apply (isColimitOfPreserves (tensorRight ((cHxy x y).pt ⊗ (cHxy y z).pt)) (hcMx x)).hom_ext
    intro i
    apply (isColimitOfPreserves (tensorRight ((cHxy y z).pt) ⋙ tensorLeft ((Dx x).obj i))
      (hcHxy x y)).hom_ext
    intro j
    apply (isColimitOfPreserves (tensorLeft ((Hxy x y).obj j) ⋙ tensorLeft ((Dx x).obj i))
      (hcHxy y z)).hom_ext
    intro k
    change ((Dx x).obj i ◁ ((Hxy x y).obj j ◁ (cHxy y z).ι.app k)) ≫
        ((Dx x).obj i ◁ ((cHxy x y).ι.app j ▷ (cHxy y z).pt)) ≫
        ((cMx x).ι.app i ▷ ((cHxy x y).pt ⊗ (cHxy y z).pt)) ≫
        (Mx x ◁ eComp V ((S.ι.app ⊥).obj x) ((S.ι.app ⊥).obj y) ((S.ι.app ⊥).obj z)) ≫ actM x z =
      ((Dx x).obj i ◁ ((Hxy x y).obj j ◁ (cHxy y z).ι.app k)) ≫
        ((Dx x).obj i ◁ ((cHxy x y).ι.app j ▷ (cHxy y z).pt)) ≫
        ((cMx x).ι.app i ▷ ((cHxy x y).pt ⊗ (cHxy y z).pt)) ≫
        (α_ (Mx x) (cHxy x y).pt (cHxy y z).pt).inv ≫ (actM x y ▷ (cHxy y z).pt) ≫ actM y z
    have htest :
        ((Dx x).obj i ◁ ((Hxy x y).obj j ◁ (cHxy y z).ι.app k)) ≫
        ((Dx x).obj i ◁ ((cHxy x y).ι.app j ▷ (cHxy y z).pt)) ≫
        ((cMx x).ι.app i ▷ ((cHxy x y).pt ⊗ (cHxy y z).pt)) =
        ((cMx x).ι.app i ⊗ₘ ((cHxy x y).ι.app j ⊗ₘ (cHxy y z).ι.app k)) := by
      have h1 : ((Hxy x y).obj j ◁ (cHxy y z).ι.app k) ≫ ((cHxy x y).ι.app j ▷ (cHxy y z).pt) =
          ((cHxy x y).ι.app j ⊗ₘ (cHxy y z).ι.app k) := (tensorHom_def' _ _).symm
      rw [← whiskerLeft_comp_assoc, h1]
      exact (tensorHom_def' _ _).symm
    have hrew : ∀ {W : V} (f g : Mx x ⊗ ((cHxy x y).pt ⊗ (cHxy y z).pt) ⟶ W),
        ((cMx x).ι.app i ⊗ₘ ((cHxy x y).ι.app j ⊗ₘ (cHxy y z).ι.app k)) ≫ f =
          ((cMx x).ι.app i ⊗ₘ ((cHxy x y).ι.app j ⊗ₘ (cHxy y z).ι.app k)) ≫ g →
        ((Dx x).obj i ◁ ((Hxy x y).obj j ◁ (cHxy y z).ι.app k)) ≫
          ((Dx x).obj i ◁ ((cHxy x y).ι.app j ▷ (cHxy y z).pt)) ≫
          ((cMx x).ι.app i ▷ ((cHxy x y).pt ⊗ (cHxy y z).pt)) ≫ f =
        ((Dx x).obj i ◁ ((Hxy x y).obj j ◁ (cHxy y z).ι.app k)) ≫
          ((Dx x).obj i ◁ ((cHxy x y).ι.app j ▷ (cHxy y z).pt)) ≫
          ((cMx x).ι.app i ▷ ((cHxy x y).pt ⊗ (cHxy y z).pt)) ≫ g := by
      intro W f g hfg
      simpa only [Category.assoc] using congrArg (· ≫ f) htest |>.trans
        (hfg.trans (congrArg (· ≫ g) htest.symm))
    apply hrew
    let m := max i (max j k)
    have him : i ≤ m := le_max_left i (max j k)
    have hjm : j ≤ m := (le_max_left j k).trans (le_max_right i (max j k))
    have hkm : k ≤ m := (le_max_right j k).trans (le_max_right i (max j k))
    have hwi : (Dx x).map (homOfLE him) ≫ (cMx x).ι.app m = (cMx x).ι.app i := (cMx x).w _
    have hwj : (Hxy x y).map (homOfLE hjm) ≫ (cHxy x y).ι.app m = (cHxy x y).ι.app j :=
      (cHxy x y).w _
    have hwk : (Hxy y z).map (homOfLE hkm) ≫ (cHxy y z).ι.app m = (cHxy y z).ι.app k :=
      (cHxy y z).w _
    rw [← hwi, ← hwj, ← hwk, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    congr 1
    have hcomp_m : ((cHxy x y).ι.app m ⊗ₘ (cHxy y z).ι.app m) ≫
        eComp V ((S.ι.app ⊥).obj x) ((S.ι.app ⊥).obj y) ((S.ι.app ⊥).obj z) =
        eComp V ((chainMap D m).obj x) ((chainMap D m).obj y) ((chainMap D m).obj z) ≫
          (cHxy x z).ι.app m :=
      (mapHom_eComp (S.ι.app m) _ _ _).symm
    have hmid : ((Dx x).obj m ◁ eComp V ((chainMap D m).obj x) ((chainMap D m).obj y)
          ((chainMap D m).obj z)) ≫ actStage m x z =
        (α_ ((Dx x).obj m) ((Hxy x y).obj m) ((Hxy y z).obj m)).inv ≫
          (actStage m x y ▷ (Hxy y z).obj m) ≫ actStage m y z := by
      have hm := (WalkingRightModule.ofEnrichedDiagram ((stageL hR (D := D) m).obj F)).assoc
        ((chainMap D m).obj x) ((chainMap D m).obj y) ((chainMap D m).obj z)
      have hm' := congrArg ((α_ ((Dx x).obj m) ((Hxy x y).obj m) ((Hxy y z).obj m)).inv ≫ ·) hm
      exact (Iso.inv_hom_id_assoc _ _).symm.trans hm'
    calc ((cMx x).ι.app m ⊗ₘ ((cHxy x y).ι.app m ⊗ₘ (cHxy y z).ι.app m)) ≫
          (Mx x ◁ eComp V ((S.ι.app ⊥).obj x) ((S.ι.app ⊥).obj y) ((S.ι.app ⊥).obj z)) ≫ actM x z
        = (((Dx x).obj m ◁ eComp V ((chainMap D m).obj x) ((chainMap D m).obj y) ((chainMap D m).obj z)) ≫
            ((cMx x).ι.app m ⊗ₘ (cHxy x z).ι.app m)) ≫ actM x z := by
          rw [← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom]
          have hstep : ((cMx x).ι.app m ≫ 𝟙 (Mx x) ⊗ₘ
              ((cHxy x y).ι.app m ⊗ₘ (cHxy y z).ι.app m) ≫
                eComp V ((S.ι.app ⊥).obj x) ((S.ι.app ⊥).obj y) ((S.ι.app ⊥).obj z)) =
              ((Dx x).obj m ◁ eComp V ((chainMap D m).obj x) ((chainMap D m).obj y)
                ((chainMap D m).obj z)) ≫ ((cMx x).ι.app m ⊗ₘ (cHxy x z).ι.app m) := by
            erw [Category.comp_id, hcomp_m, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
          rw [hstep]
      _ = ((Dx x).obj m ◁ eComp V ((chainMap D m).obj x) ((chainMap D m).obj y) ((chainMap D m).obj z)) ≫
            actStage m x z ≫ (cMx z).ι.app m := by
          rw [Category.assoc, hactM_diag]
      _ = ((α_ ((Dx x).obj m) ((Hxy x y).obj m) ((Hxy y z).obj m)).inv ≫
            (actStage m x y ▷ (Hxy y z).obj m) ≫ actStage m y z) ≫ (cMx z).ι.app m := by
          rw [← Category.assoc]
          exact congrArg (· ≫ (cMx z).ι.app m) hmid
      _ = (α_ ((Dx x).obj m) ((Hxy x y).obj m) ((Hxy y z).obj m)).inv ≫
            (actStage m x y ▷ (Hxy y z).obj m) ≫
            ((cMx y).ι.app m ⊗ₘ (cHxy y z).ι.app m) ≫ actM y z := by
          simp only [Category.assoc, hactM_diag]
      _ = (α_ ((Dx x).obj m) ((Hxy x y).obj m) ((Hxy y z).obj m)).inv ≫
            (((cMx x).ι.app m ⊗ₘ (cHxy x y).ι.app m) ⊗ₘ (cHxy y z).ι.app m) ≫
            (actM x y ▷ (cHxy y z).pt) ≫ actM y z := by
          congr 1
          have hstep : (actStage m x y ▷ (Hxy y z).obj m) ≫
              ((cMx y).ι.app m ⊗ₘ (cHxy y z).ι.app m) =
              (((cMx x).ι.app m ⊗ₘ (cHxy x y).ι.app m) ⊗ₘ (cHxy y z).ι.app m) ≫
                (actM x y ▷ (cHxy y z).pt) := by
            erw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
              ← hactM_diag, ← tensorHom_id (actM x y), tensorHom_comp_tensorHom, Category.comp_id]
          rw [← Category.assoc, hstep, Category.assoc]
      _ = ((cMx x).ι.app m ⊗ₘ ((cHxy x y).ι.app m ⊗ₘ (cHxy y z).ι.app m)) ≫
            (α_ (Mx x) (cHxy x y).pt (cHxy y z).pt).inv ≫
            (actM x y ▷ (cHxy y z).pt) ≫ actM y z := by
          exact (associator_inv_naturality_assoc _ _ _ _).symm
  -- Define `M̃_mod : WalkingRightModule S.pt.str` via `eObj : D.obj ⊥ ≃ S.pt`
  let M_mod : WalkingRightModule S.pt.str :=
    { obj a := Mx (eObj.symm a)
      act a b :=
        (Mx (eObj.symm a) ◁ FilteredEnrichedColimits.castHom (C := S.pt)
          (eObj.apply_symm_apply a).symm (eObj.apply_symm_apply b).symm) ≫
          actM (eObj.symm a) (eObj.symm b)
      unit a := by
        have haux : ∀ (b : S.pt) (hb : a = b),
            eId V a ≫ FilteredEnrichedColimits.castHom (C := S.pt) hb hb = eId V b := by
          rintro _ rfl; simp [FilteredEnrichedColimits.castHom]
        change (Mx (eObj.symm a) ◁ eId V a) ≫
            (Mx (eObj.symm a) ◁ FilteredEnrichedColimits.castHom (C := S.pt)
              (eObj.apply_symm_apply a).symm (eObj.apply_symm_apply a).symm) ≫
            actM (eObj.symm a) (eObj.symm a) = (ρ_ (Mx (eObj.symm a))).hom
        rw [← whiskerLeft_comp_assoc, haux _ (eObj.apply_symm_apply a).symm]
        exact hactM_unit (eObj.symm a)
      assoc a b c := by
        have haux : ∀ (a' b' c' : S.pt) (ha : a = a') (hb : b = b') (hc : c = c'),
            eComp V a b c ≫ FilteredEnrichedColimits.castHom (C := S.pt) ha hc =
              (FilteredEnrichedColimits.castHom (C := S.pt) ha hb ⊗ₘ
                FilteredEnrichedColimits.castHom (C := S.pt) hb hc) ≫ eComp V a' b' c' := by
          rintro _ _ _ rfl rfl rfl; simp [FilteredEnrichedColimits.castHom]
        change (α_ (Mx (eObj.symm a)) (a ⟶[V] b) (b ⟶[V] c)).hom ≫
            (Mx (eObj.symm a) ◁ eComp V a b c) ≫
            (Mx (eObj.symm a) ◁ FilteredEnrichedColimits.castHom (C := S.pt)
              (eObj.apply_symm_apply a).symm (eObj.apply_symm_apply c).symm) ≫
            actM (eObj.symm a) (eObj.symm c) =
          (((Mx (eObj.symm a) ◁ FilteredEnrichedColimits.castHom (C := S.pt)
              (eObj.apply_symm_apply a).symm (eObj.apply_symm_apply b).symm) ≫
              actM (eObj.symm a) (eObj.symm b)) ▷ (b ⟶[V] c)) ≫
            (Mx (eObj.symm b) ◁ FilteredEnrichedColimits.castHom (C := S.pt)
              (eObj.apply_symm_apply b).symm (eObj.apply_symm_apply c).symm) ≫
            actM (eObj.symm b) (eObj.symm c)
        rw [← whiskerLeft_comp_assoc, haux _ _ _ (eObj.apply_symm_apply a).symm
          (eObj.apply_symm_apply b).symm (eObj.apply_symm_apply c).symm,
          tensorHom_def, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
          ← associator_naturality_middle_assoc, ← associator_naturality_right_assoc]
        erw [hactM_assoc (eObj.symm a) (eObj.symm b) (eObj.symm c)]
        erw [whisker_exchange_assoc, comp_whiskerRight_assoc] }
  let M_tilde : EnrichedFunctorCategory V S.pt V := WalkingRightModule.enrichedDiagram M_mod
  -- Isomorphism `eRes : (restriction V (S.ι.app ⊥)).obj M_tilde ≅ cM.pt`
  let eRes : (restriction V (S.ι.app ⊥)).obj M_tilde ≅ cM.pt :=
    isoOfOrdinaryComponents
      (fun x ↦ eqToIso (congrArg Mx (eObj.symm_apply_apply x))) (fun x y ↦ by
        apply (WalkingRightModule.enrichedNaturality_iff _ _ _ x y).2
        change (eqToHom (congrArg Mx (eObj.symm_apply_apply x)) ▷ (x ⟶[V] y)) ≫
            (WalkingRightModule.ofEnrichedDiagram cM.pt).act x y =
          uncurry ((S.ι.app ⊥).map x y ≫ curry (M_mod.act ((S.ι.app ⊥).obj x) ((S.ι.app ⊥).obj y))) ≫
            eqToHom (congrArg Mx (eObj.symm_apply_apply y))
        rw [uncurry_natural_left, uncurry_curry]
        have hMmod : ∀ (x' y' : D.obj ⊥) (hx : x' = x) (hy : y' = y)
            (px : (S.ι.app ⊥).obj x = (S.ι.app ⊥).obj x')
            (py : (S.ι.app ⊥).obj y = (S.ι.app ⊥).obj y'),
            (Mx x' ◁ (S.ι.app ⊥).map x y) ≫
              (Mx x' ◁ FilteredEnrichedColimits.castHom (C := S.pt) px py) ≫
              actM x' y' ≫ eqToHom (congrArg Mx hy) =
            (eqToHom (congrArg Mx hx) ▷ (x ⟶[V] y)) ≫
              (Mx x ◁ (S.ι.app ⊥).map x y) ≫ actM x y := by
          rintro _ _ rfl rfl _ _
          simp [FilteredEnrichedColimits.castHom]
        dsimp only [M_mod]
        rw [Category.assoc, Category.assoc]
        rw [hMmod (eObj.symm ((S.ι.app ⊥).obj x)) (eObj.symm ((S.ι.app ⊥).obj y))
          (eObj.symm_apply_apply x) (eObj.symm_apply_apply y) _ _]
        congr 1
        apply (isColimitOfPreserves (tensorRight (x ⟶[V] y)) (hcMx x)).hom_ext
        intro j
        change ((cMx x).ι.app j ▷ (x ⟶[V] y)) ≫ (WalkingRightModule.ofEnrichedDiagram cM.pt).act x y =
          ((cMx x).ι.app j ▷ (x ⟶[V] y)) ≫ (Mx x ◁ (S.ι.app ⊥).map x y) ≫ actM x y
        have hcomp_cM := (WalkingRightModule.enrichedNaturality_iff _ _ _ x y).1
          (component_naturality (cM.ι.app j) x y)
        erw [hcomp_cM]
        have hrest : (WalkingRightModule.ofEnrichedDiagram (G.obj j)).act x y =
            ((Dx x).obj j ◁ (chainMap D j).map x y) ≫ actStage j x y :=
          uncurry_natural_left _ _
        rw [hrest]
        have hfmap : (chainMap D j).map x y ≫ (cHxy x y).ι.app j = (S.ι.app ⊥).map x y := by
          have hc := mapHom_comp (chainMap_cocone S j) rfl rfl
            (congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj x) (chainMap_cocone S j))
            (congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj y) (chainMap_cocone S j)) rfl rfl
          simp only [mapHom_rfl] at hc
          exact hc
        refine (Category.assoc _ _ _).trans ?_
        calc ((Dx x).obj j ◁ (chainMap D j).map x y) ≫ actStage j x y ≫ (cMx y).ι.app j
            = ((Dx x).obj j ◁ (chainMap D j).map x y) ≫
                ((cMx x).ι.app j ⊗ₘ (cHxy x y).ι.app j) ≫ actM x y := by
              rw [hactM_diag]
          _ = ((cMx x).ι.app j ▷ (x ⟶[V] y)) ≫ (Mx x ◁ (S.ι.app ⊥).map x y) ≫ actM x y := by
              rw [tensorHom_def'_assoc, ← whiskerLeft_comp_assoc, hfmap, whisker_exchange_assoc]
              rfl)
  -- Universal property of `M_tilde`: construct `φ_top : (topL hR S).obj F ⟶ M_tilde` and its inverse!
  let uM : F ⟶ (restriction V (S.ι.app ⊥)).obj M_tilde :=
    (stageAdj hR (D := D) ⊥).unit.app F ≫ cM.ι.app ⊥ ≫ eRes.inv
  let φ_top : (topL hR S).obj F ⟶ M_tilde := ((topAdj hR S).homEquiv F M_tilde).symm uM
  let γ : cM.pt ⟶ (restriction V (S.ι.app ⊥)).obj ((topL hR S).obj F) :=
    hcM.desc (chainLeftKanCocone hR S F)
  have hγ_act (x y : D.obj ⊥) :
      (component γ x ▷ (cHxy x y).pt) ≫
        (WalkingRightModule.ofEnrichedDiagram ((topL hR S).obj F)).act
          ((S.ι.app ⊥).obj x) ((S.ι.app ⊥).obj y) =
      actM x y ≫ component γ y := by
    apply (isColimitOfPreserves (tensorRight (cHxy x y).pt) (hcMx x)).hom_ext
    intro j
    apply (isColimitOfPreserves (tensorLeft ((Dx x).obj j)) (hcHxy x y)).hom_ext
    intro k
    change ((Dx x).obj j ◁ (cHxy x y).ι.app k) ≫ ((cMx x).ι.app j ▷ (cHxy x y).pt) ≫
        (component γ x ▷ (cHxy x y).pt) ≫
        (WalkingRightModule.ofEnrichedDiagram ((topL hR S).obj F)).act
          ((S.ι.app ⊥).obj x) ((S.ι.app ⊥).obj y) =
      ((Dx x).obj j ◁ (cHxy x y).ι.app k) ≫ ((cMx x).ι.app j ▷ (cHxy x y).pt) ≫
        actM x y ≫ component γ y
    have h2test : ((Dx x).obj j ◁ (cHxy x y).ι.app k) ≫ ((cMx x).ι.app j ▷ (cHxy x y).pt) =
        ((cMx x).ι.app j ⊗ₘ (cHxy x y).ι.app k) := (tensorHom_def' _ _).symm
    rw [← Category.assoc ((Dx x).obj j ◁ _), h2test, ← Category.assoc ((Dx x).obj j ◁ _), h2test]
    let m := max j k
    have hjm : j ≤ m := le_max_left j k
    have hkm : k ≤ m := le_max_right j k
    have hwj : (Dx x).map (homOfLE hjm) ≫ (cMx x).ι.app m = (cMx x).ι.app j := (cMx x).w _
    have hwk : (Hxy x y).map (homOfLE hkm) ≫ (cHxy x y).ι.app m = (cHxy x y).ι.app k :=
      (cHxy x y).w _
    rw [← hwj, ← hwk, ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
    congr 1
    rw [← Category.assoc _ (actM x y), hactM_diag, Category.assoc]
    have hγm (z : D.obj ⊥) : (cMx z).ι.app m ≫ component γ z =
        component (stageCoconeTrans hR S F m) ((chainMap D m).obj z) ≫
        eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj
          (congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj z) (chainMap_cocone S m))) := by
      have hf := congrArg (fun t ↦ component t z) (hcM.fac (chainLeftKanCocone hR S F) m)
      simp only [component_comp, chainLeftKanCocone, restriction_map_component,
        component_restrictionCompEqIso_hom] at hf
      exact hf
    have hnat := (WalkingRightModule.enrichedNaturality_iff _ _ _
      ((chainMap D m).obj x) ((chainMap D m).obj y)).1
      (component_naturality (stageCoconeTrans hR S F m)
        ((chainMap D m).obj x) ((chainMap D m).obj y))
    have hrest_act :
        (WalkingRightModule.ofEnrichedDiagram
          ((restriction V (S.ι.app m)).obj ((topL hR S).obj F))).act
          ((chainMap D m).obj x) ((chainMap D m).obj y) =
        (((topL hR S).obj F).toEnrichedFunctor.obj ((S.ι.app m).obj ((chainMap D m).obj x)) ◁
          (S.ι.app m).map ((chainMap D m).obj x) ((chainMap D m).obj y)) ≫
        (WalkingRightModule.ofEnrichedDiagram ((topL hR S).obj F)).act
          ((S.ι.app m).obj ((chainMap D m).obj x)) ((S.ι.app m).obj ((chainMap D m).obj y)) :=
      uncurry_natural_left _ _
    rw [hrest_act] at hnat
    have hx1 : (S.ι.app m).obj ((chainMap D m).obj x) = (S.ι.app ⊥).obj x :=
      congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj x) (chainMap_cocone S m)
    have hy1 : (S.ι.app m).obj ((chainMap D m).obj y) = (S.ι.app ⊥).obj y :=
      congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj y) (chainMap_cocone S m)
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc]
    erw [Category.comp_id]
    rw [hγm x, hγm y, tensorHom_def, comp_whiskerRight_assoc, Category.assoc]
    have htr : ∀ (a₁ a₂ : S.pt) (ha1 : (S.ι.app m).obj ((chainMap D m).obj x) = a₁)
        (ha2 : (S.ι.app m).obj ((chainMap D m).obj y) = a₂),
        ((eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj ha1) ▷
            ((chainMap D m).obj x ⟶[V] (chainMap D m).obj y)) ≫
          (((topL hR S).obj F).toEnrichedFunctor.obj a₁ ◁ mapHom (S.ι.app m) ha1 ha2)) ≫
          (WalkingRightModule.ofEnrichedDiagram ((topL hR S).obj F)).act a₁ a₂ =
        (((topL hR S).obj F).toEnrichedFunctor.obj ((S.ι.app m).obj ((chainMap D m).obj x)) ◁
            (S.ι.app m).map ((chainMap D m).obj x) ((chainMap D m).obj y)) ≫
          (WalkingRightModule.ofEnrichedDiagram ((topL hR S).obj F)).act
            ((S.ι.app m).obj ((chainMap D m).obj x)) ((S.ι.app m).obj ((chainMap D m).obj y)) ≫
          eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj ha2) := by
      rintro _ _ rfl rfl
      simp [mapHom_rfl]
    change (component (stageCoconeTrans hR S F m) ((chainMap D m).obj x) ▷ _) ≫
      ((eqToHom _ ▷ _) ≫ (_ ◁ mapHom (S.ι.app m) hx1 hy1)) ≫ _ = _
    erw [htr _ _ hx1 hy1]
    have h := congrArg (· ≫ eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj hy1)) hnat
    simp only [Category.assoc] at h ⊢
    exact h
  let ψ_mod : WalkingRightModule.Hom (WalkingRightModule.ofEnrichedDiagram M_tilde)
      (WalkingRightModule.ofEnrichedDiagram ((topL hR S).obj F)) :=
    { app a := component γ (eObj.symm a) ≫
        eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj (eObj.apply_symm_apply a))
      comm a b := by
        have hMact : (WalkingRightModule.ofEnrichedDiagram M_tilde).act a b = M_mod.act a b :=
          uncurry_curry _
        rw [hMact]
        have haux : ∀ (a' b' : S.pt) (ha : (S.ι.app ⊥).obj (eObj.symm a) = a')
            (hb : (S.ι.app ⊥).obj (eObj.symm b) = b'),
            ((component γ (eObj.symm a) ≫
                eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj ha)) ▷ (a' ⟶[V] b')) ≫
              (WalkingRightModule.ofEnrichedDiagram ((topL hR S).obj F)).act a' b' =
            ((Mx (eObj.symm a) ◁ FilteredEnrichedColimits.castHom (C := S.pt) ha.symm hb.symm) ≫
              actM (eObj.symm a) (eObj.symm b)) ≫ component γ (eObj.symm b) ≫
              eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj hb) := by
          rintro _ _ rfl rfl
          simp only [eqToHom_refl, Category.comp_id, FilteredEnrichedColimits.castHom,
            whiskerLeft_id, Category.id_comp]
          exact hγ_act (eObj.symm a) (eObj.symm b)
        exact haux a b (eObj.apply_symm_apply a) (eObj.apply_symm_apply b) }
  let ψ_top : M_tilde ⟶ (topL hR S).obj F :=
    (WalkingRightModule.diagramToModule (E := S.pt.str)).preimage ψ_mod
  have hγ_eq : eRes.hom ≫ γ = (restriction V (S.ι.app ⊥)).map ψ_top := by
    apply ordinaryComponent_ext
    intro x
    have hψ := congrArg (fun m ↦ WalkingRightModule.Hom.app m ((S.ι.app ⊥).obj x))
      ((WalkingRightModule.diagramToModule (E := S.pt.str)).map_preimage ψ_mod)
    simp only [component_comp, restriction_map_component]
    have hψ' : component ψ_top ((S.ι.app ⊥).obj x) = ψ_mod.app ((S.ι.app ⊥).obj x) := hψ
    rw [hψ']
    dsimp only [eRes, ψ_mod]
    rw [component_isoOfOrdinaryComponents_hom]
    have haux : ∀ (x' : D.obj ⊥) (hx : x' = x) (px : (S.ι.app ⊥).obj x' = (S.ι.app ⊥).obj x),
        eqToHom (congrArg Mx hx) ≫ component γ x =
          component γ x' ≫ eqToHom (congrArg ((topL hR S).obj F).toEnrichedFunctor.obj px) := by
      rintro _ rfl _
      simp
    exact haux _ (eObj.symm_apply_apply x) (eObj.apply_symm_apply ((S.ι.app ⊥).obj x))
  have hφψ : φ_top ≫ ψ_top = 𝟙 ((topL hR S).obj F) := by
    apply ((topAdj hR S).homEquiv F _).injective
    rw [(topAdj hR S).homEquiv_unit, (topAdj hR S).homEquiv_unit,
      (restriction V (S.ι.app ⊥)).map_id, (restriction V (S.ι.app ⊥)).map_comp, ← Category.assoc]
    dsimp only [φ_top]
    rw [adj_unit_map_homEquiv_symm]
    dsimp only [uM]
    rw [Category.assoc, Category.assoc, ← hγ_eq, Iso.inv_hom_id_assoc]
    have hfac := hcM.fac (chainLeftKanCocone hR S F) ⊥
    rw [hfac]
    dsimp only [chainLeftKanCocone]
    rw [stageCoconeTrans_unit hR S F ⊥]
    exact (Category.comp_id _).symm
  have hγ_retract : γ ≫ (restriction V (S.ι.app ⊥)).map φ_top ≫ eRes.hom = 𝟙 cM.pt := by
    apply hcM.hom_ext
    intro j
    rw [Category.comp_id, ← Category.assoc, hcM.fac (chainLeftKanCocone hR S F) j]
    let eObjJ : D.obj ⊥ ≃ D.obj j := Equiv.ofBijective (chainMap D j).obj (hBij j)
    let ιM_mod : WalkingRightModule.Hom
        (WalkingRightModule.ofEnrichedDiagram ((stageL hR (D := D) j).obj F))
        (WalkingRightModule.ofEnrichedDiagram ((restriction V (S.ι.app j)).obj M_tilde)) :=
      { app z :=
          eqToHom (congrArg ((stageL hR (D := D) j).obj F).toEnrichedFunctor.obj
            (eObjJ.apply_symm_apply z).symm) ≫
          (cMx (eObjJ.symm z)).ι.app j ≫
          eqToHom (congrArg Mx (by
            have h1 : (S.ι.app j).obj z = (S.ι.app ⊥).obj (eObjJ.symm z) := by
              rw [← chainMap_cocone S j]
              exact congrArg (S.ι.app j).obj (eObjJ.apply_symm_apply z).symm
            exact (eObj.symm_apply_apply (eObjJ.symm z)).symm.trans
              (congrArg eObj.symm h1.symm)))
        comm z₁ z₂ := by
          let x := eObjJ.symm z₁
          let y := eObjJ.symm z₂
          have hrest_act :
              (WalkingRightModule.ofEnrichedDiagram
                ((restriction V (S.ι.app j)).obj M_tilde)).act z₁ z₂ =
              (Mx (eObj.symm ((S.ι.app j).obj z₁)) ◁ (S.ι.app j).map z₁ z₂) ≫
                M_mod.act ((S.ι.app j).obj z₁) ((S.ι.app j).obj z₂) := by
            change uncurry ((S.ι.app j).map z₁ z₂ ≫ curry (M_mod.act _ _)) = _
            rw [uncurry_natural_left, uncurry_curry]
          rw [hrest_act]
          have haux : ∀ (w₁ w₂ : D.obj j) (hw1 : (chainMap D j).obj x = w₁)
              (hw2 : (chainMap D j).obj y = w₂)
              (hx : x = eObj.symm ((S.ι.app j).obj w₁))
              (hy : y = eObj.symm ((S.ι.app j).obj w₂))
              (qa : (S.ι.app j).obj w₁ = (S.ι.app ⊥).obj (eObj.symm ((S.ι.app j).obj w₁)))
              (qb : (S.ι.app j).obj w₂ = (S.ι.app ⊥).obj (eObj.symm ((S.ι.app j).obj w₂))),
              ((eqToHom (congrArg ((stageL hR (D := D) j).obj F).toEnrichedFunctor.obj hw1.symm) ≫
                (cMx x).ι.app j ≫ eqToHom (congrArg Mx hx)) ▷ (w₁ ⟶[V] w₂)) ≫
                (Mx (eObj.symm ((S.ι.app j).obj w₁)) ◁ (S.ι.app j).map w₁ w₂) ≫
                (Mx (eObj.symm ((S.ι.app j).obj w₁)) ◁
                  FilteredEnrichedColimits.castHom (C := S.pt) qa qb) ≫
                actM (eObj.symm ((S.ι.app j).obj w₁)) (eObj.symm ((S.ι.app j).obj w₂)) =
              (WalkingRightModule.ofEnrichedDiagram ((stageL hR (D := D) j).obj F)).act w₁ w₂ ≫
                eqToHom (congrArg ((stageL hR (D := D) j).obj F).toEnrichedFunctor.obj hw2.symm) ≫
                (cMx y).ι.app j ≫ eqToHom (congrArg Mx hy) := by
            rintro _ _ rfl rfl hx hy qa qb
            simp only [eqToHom_refl, Category.id_comp, comp_whiskerRight_assoc]
            have hinner : ∀ (x' y' : D.obj ⊥) (hx' : x = x') (hy' : y = y')
                (qa' : (S.ι.app j).obj ((chainMap D j).obj x) = (S.ι.app ⊥).obj x')
                (qb' : (S.ι.app j).obj ((chainMap D j).obj y) = (S.ι.app ⊥).obj y'),
                (eqToHom (congrArg Mx hx') ▷ ((chainMap D j).obj x ⟶[V] (chainMap D j).obj y)) ≫
                (Mx x' ◁ (S.ι.app j).map ((chainMap D j).obj x) ((chainMap D j).obj y)) ≫
                (Mx x' ◁ FilteredEnrichedColimits.castHom (C := S.pt) qa' qb') ≫ actM x' y' =
                (Mx x ◁ (cHxy x y).ι.app j) ≫ actM x y ≫ eqToHom (congrArg Mx hy') := by
              rintro _ _ rfl rfl qa' qb'
              simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id,
                ← whiskerLeft_comp_assoc]
              rfl
            rw [hinner _ _ hx hy qa qb]
            erw [← tensorHom_def_assoc, ← Category.assoc, hactM_diag, Category.assoc]
          dsimp only [M_mod]
          have hxz (z : D.obj j) : eObjJ.symm z = eObj.symm ((S.ι.app j).obj z) := by
            have h1 : (S.ι.app j).obj z = (S.ι.app ⊥).obj (eObjJ.symm z) := by
              rw [← chainMap_cocone S j]
              exact congrArg (S.ι.app j).obj (eObjJ.apply_symm_apply z).symm
            exact (eObj.symm_apply_apply (eObjJ.symm z)).symm.trans (congrArg eObj.symm h1.symm)
          exact haux z₁ z₂ (eObjJ.apply_symm_apply z₁) (eObjJ.apply_symm_apply z₂) (hxz z₁) (hxz z₂)
            (eObj.apply_symm_apply ((S.ι.app j).obj z₁)).symm
            (eObj.apply_symm_apply ((S.ι.app j).obj z₂)).symm }
    let ιM : (stageL hR (D := D) j).obj F ⟶ (restriction V (S.ι.app j)).obj M_tilde :=
      (WalkingRightModule.diagramToModule (E := (D.obj j).str)).preimage ιM_mod
    have hιM_app (z : D.obj j) : component ιM z = ιM_mod.app z := by
      have h := congrArg (fun m ↦ WalkingRightModule.Hom.app m z)
        ((WalkingRightModule.diagramToModule (E := (D.obj j).str)).map_preimage ιM_mod)
      exact h
    have hιM_eq : (restriction V (chainMap D j)).map ιM ≫
        (restrictionCompEqIso V (chainMap_cocone S j)).hom.app M_tilde ≫ eRes.hom = cM.ι.app j := by
      apply ordinaryComponent_ext
      intro x
      simp only [component_comp, restriction_map_component, component_restrictionCompEqIso_hom,
        hιM_app]
      dsimp only [ιM_mod, eRes]
      rw [component_isoOfOrdinaryComponents_hom]
      have haux : ∀ (x' : D.obj ⊥) (hx : x' = x)
          (p1 : (chainMap D j).obj x' = (chainMap D j).obj x)
          (p2 : x' = eObj.symm ((S.ι.app j).obj ((chainMap D j).obj x)))
          (p3 : (S.ι.app j).obj ((chainMap D j).obj x) = (S.ι.app ⊥).obj x)
          (p4 : eObj.symm ((S.ι.app ⊥).obj x) = x),
          (eqToHom (congrArg ((stageL hR (D := D) j).obj F).toEnrichedFunctor.obj p1.symm) ≫
            (cMx x').ι.app j ≫ eqToHom (congrArg Mx p2)) ≫
            eqToHom (congrArg (fun a : S.pt ↦ Mx (eObj.symm a)) p3) ≫
            eqToHom (congrArg Mx p4) = (cMx x).ι.app j := by
        rintro x' rfl _ p2 p3 p4
        simp only [eqToHom_refl, Category.id_comp, Category.assoc]
        have htr : eqToHom (congrArg Mx p2) ≫
            eqToHom (congrArg (fun a : S.pt ↦ Mx (eObj.symm a)) p3) ≫
            eqToHom (congrArg Mx p4) = 𝟙 (Mx x') := by
          rw [← Category.assoc, eqToHom_trans, eqToHom_trans, eqToHom_refl]
        rw [htr]
        exact Category.comp_id _
      have p3 : (S.ι.app j).obj ((chainMap D j).obj x) = (S.ι.app ⊥).obj x :=
        congrArg (fun t : D.obj ⊥ ⟶ S.pt ↦ t.obj x) (chainMap_cocone S j)
      exact haux _ (eObjJ.symm_apply_apply x) (congrArg (chainMap D j).obj (eObjJ.symm_apply_apply x))
        ((eObjJ.symm_apply_apply x).trans
          ((eObj.symm_apply_apply x).symm.trans (congrArg eObj.symm p3.symm)))
        p3 (eObj.symm_apply_apply x)
    have hιM_phi : stageCoconeTrans hR S F j ≫ (restriction V (S.ι.app j)).map φ_top = ιM := by
      apply ((stageAdj hR (D := D) j).homEquiv F _).injective
      rw [(stageAdj hR (D := D) j).homEquiv_unit, (stageAdj hR (D := D) j).homEquiv_unit]
      apply (cancel_mono ((restrictionCompEqIso V (chainMap_cocone S j)).hom.app M_tilde)).1
      apply (cancel_mono eRes.hom).1
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hιM_eq]
      have hnat_comp : (restriction V (chainMap D j)).map ((restriction V (S.ι.app j)).map φ_top) ≫
          (restrictionCompEqIso V (chainMap_cocone S j)).hom.app M_tilde =
          (restrictionCompEqIso V (chainMap_cocone S j)).hom.app ((topL hR S).obj F) ≫
            (restriction V (S.ι.app ⊥)).map φ_top :=
        (restrictionCompEqIso V (chainMap_cocone S j)).hom.naturality φ_top
      calc (stageAdj hR (D := D) j).unit.app F ≫
            (restriction V (chainMap D j)).map
              (stageCoconeTrans hR S F j ≫ (restriction V (S.ι.app j)).map φ_top) ≫
            (restrictionCompEqIso V (chainMap_cocone S j)).hom.app M_tilde ≫ eRes.hom
          = ((stageAdj hR (D := D) j).unit.app F ≫
              (restriction V (chainMap D j)).map (stageCoconeTrans hR S F j) ≫
              (restrictionCompEqIso V (chainMap_cocone S j)).hom.app ((topL hR S).obj F)) ≫
            (restriction V (S.ι.app ⊥)).map φ_top ≫ eRes.hom := by
              rw [(restriction V (chainMap D j)).map_comp]
              simp only [Category.assoc]
              congr 2
              rw [← Category.assoc _ ((restrictionCompEqIso V (chainMap_cocone S j)).hom.app _),
                hnat_comp, Category.assoc]
        _ = ((topAdj hR S).unit.app F ≫ (restriction V (S.ι.app ⊥)).map φ_top) ≫ eRes.hom := by
              rw [stageCoconeTrans_unit hR S F j, Category.assoc]
        _ = (stageAdj hR (D := D) ⊥).unit.app F ≫ cM.ι.app ⊥ := by
              dsimp only [φ_top]
              rw [adj_unit_map_homEquiv_symm]
              dsimp only [uM]
              rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        _ = (stageAdj hR (D := D) j).unit.app F ≫ cM.ι.app j := by
              have hbot := stageTrans_unit hR F (homOfLE (bot_le : (⊥ : J) ≤ j))
              have hcw := cM.w (homOfLE (bot_le : (⊥ : J) ≤ j))
              rw [← hbot, Category.assoc]
              exact congrArg ((stageAdj hR (D := D) ⊥).unit.app F ≫ ·) hcw.symm
    have hnat_comp : (restriction V (chainMap D j)).map ((restriction V (S.ι.app j)).map φ_top) ≫
        (restrictionCompEqIso V (chainMap_cocone S j)).hom.app M_tilde =
        (restrictionCompEqIso V (chainMap_cocone S j)).hom.app ((topL hR S).obj F) ≫
          (restriction V (S.ι.app ⊥)).map φ_top :=
      (restrictionCompEqIso V (chainMap_cocone S j)).hom.naturality φ_top
    dsimp only [chainLeftKanCocone]
    calc ((restriction V (chainMap D j)).map (stageCoconeTrans hR S F j) ≫
            (restrictionCompEqIso V (chainMap_cocone S j)).hom.app ((topL hR S).obj F)) ≫
          (restriction V (S.ι.app ⊥)).map φ_top ≫ eRes.hom
        = (restriction V (chainMap D j)).map
            (stageCoconeTrans hR S F j ≫ (restriction V (S.ι.app j)).map φ_top) ≫
          (restrictionCompEqIso V (chainMap_cocone S j)).hom.app M_tilde ≫ eRes.hom := by
            rw [(restriction V (chainMap D j)).map_comp]
            simp only [Category.assoc]
            congr 1
            rw [← Category.assoc _ ((restrictionCompEqIso V (chainMap_cocone S j)).hom.app _),
              hnat_comp, Category.assoc]
      _ = cM.ι.app j := by rw [hιM_phi, hιM_eq]
  have hγ_iso : IsIso γ := by
    refine ⟨(restriction V (S.ι.app ⊥)).map φ_top ≫ eRes.hom, hγ_retract, ?_⟩
    rw [Category.assoc, hγ_eq, ← (restriction V (S.ι.app ⊥)).map_comp, hφψ,
      (restriction V (S.ι.app ⊥)).map_id]
  exact hcM.ofIsoColimit (Cocone.ext (asIso γ) (fun j ↦ hcM.fac (chainLeftKanCocone hR S F) j))

end ChainColimitConstruction

end FilteredChainLeftKan

/-! ### Section 3: Transfinite compositions of bijective-on-objects functors -/

section TransfiniteUnit

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  [IsLocallyPresentable.{w} V] [ModelCategory V]

omit [ModelCategory V] in
private theorem hasColimits_selfDiagrams' (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint)
    (C : EnrichedCat.{w, u, w} V) :
    HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V C V) := by
  let S_V := selfEnrichedCotensors hR
  let : IsLocallyPresentable.{w} (EnrichedFunctorCategory V C V) :=
    EnrichedFunctorCategory.isLocallyPresentable C selfEnrichedTensors S_V
  infer_instance

/-- The `(2) ⇒ (1)` step of HTT Proposition A.3.3.9 with coefficients `A = V`:
if `f` is surjective on objects and satisfies `HasProjectiveUnit`, then `f^*` preserves
projective cofibrations. -/
theorem restriction_preserves_projectiveCofibrations_of_hasProjectiveUnit
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint) (allCofibrant : ∀ K : V, IsCofibrant K)
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    (I_V : MorphismProperty V) [IsSmall.{w} I_V] (hI : I_V.rlp = trivialFibrations V)
    {C D : EnrichedCat.{w, u, w} V} (f : C ⟶ D) (hf : Function.Surjective f.obj)
    (h : HasProjectiveUnit f) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D) (A := V) ≤
      (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)).inverseImage
        (restriction V f) := by
  let : HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V C V) := hasColimits_selfDiagrams' hR C
  let : IsCofibrant (𝟙_ V) := allCofibrant _
  exact restriction_preserves_projectiveCofibrations_of_unit f hf
    (extensionLeftAdjunction selfEnrichedTensors (selfEnrichedCotensors hR) f)
    (fun F hF ↦ h _ _ F hF) selfEnrichedTensors (selfEnrichedCotensors hR)
    (fun _ _ _ _ i j P hi hj ↦ selfEnrichedTensors_pushoutCofibration productCof i j P hi hj)
    I_V hI

section Chain

variable (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint) (allCofibrant : ∀ K : V, IsCofibrant K)
  (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
  (I_V : MorphismProperty V) [IsSmall.{w} I_V] (hI : I_V.rlp = trivialFibrations V)
  {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {D : J ⥤ EnrichedCat.{w, u, w} V}

omit [ModelCategory V] [SuccOrder J] [WellFoundedLT J] in
private theorem stageTrans_eq {j k : J} (u : j ⟶ k) (F : EnrichedFunctorCategory V (D.obj ⊥) V) :
    stageTrans hR F u =
      (extensionLeftAdjunction selfEnrichedTensors (selfEnrichedCotensors hR) (D.map u)).unit.app
          ((stageL hR (D := D) j).obj F) ≫
        (restriction V (D.map u)).map
          (((((stageAdj hR (D := D) j).comp (extensionLeftAdjunction selfEnrichedTensors
              (selfEnrichedCotensors hR) (D.map u))).ofNatIsoRight
              (restrictionCompEqIso V (chainMap_comp D u))).leftAdjointUniq
            (stageAdj hR (D := D) k)).hom.app F) := by
  let adjU := extensionLeftAdjunction selfEnrichedTensors (selfEnrichedCotensors hR) (D.map u)
  let adjC := ((stageAdj hR (D := D) j).comp adjU).ofNatIsoRight
    (restrictionCompEqIso V (chainMap_comp D u))
  have key := Adjunction.unit_leftAdjointUniq_hom_app adjC (stageAdj hR (D := D) k) F
  have hC : adjC.unit.app F = (stageAdj hR (D := D) j).unit.app F ≫
      (restriction V (chainMap D j)).map (adjU.unit.app ((stageL hR (D := D) j).obj F)) ≫
      (restrictionCompEqIso V (chainMap_comp D u)).hom.app _ := by
    simp [adjC, Adjunction.ofNatIsoRight, Adjunction.comp, Category.assoc]
  apply ((stageAdj hR (D := D) j).homEquiv F _).injective
  rw [(stageAdj hR (D := D) j).homEquiv_unit, (stageAdj hR (D := D) j).homEquiv_unit]
  dsimp only [stageTrans]
  rw [adj_unit_map_homEquiv_symm, ← key, hC]
  have hnat := (restrictionCompEqIso V (chainMap_comp D u)).hom.naturality
    ((adjC.leftAdjointUniq (stageAdj hR (D := D) k)).hom.app F)
  simp only [Functor.comp_map] at hnat
  simp only [Category.assoc, Functor.map_comp]
  rw [← reassoc_of% hnat, Iso.hom_inv_id_app]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))

omit [SuccOrder J] [WellFoundedLT J] in
private theorem stageTrans_mem {j k : J} (u : j ⟶ k) (hstep : HasProjectiveUnit (D.map u))
    (F : EnrichedFunctorCategory V (D.obj ⊥) V) (hF : IsProjectivelyCofibrant F) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D.obj j) (A := V)
      (stageTrans hR F u) := by
  rw [stageTrans_eq hR u F]
  let : HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V (D.obj ⊥) V) :=
    hasColimits_selfDiagrams' hR _
  have hLF : IsProjectivelyCofibrant ((stageL hR (D := D) j).obj F) :=
    leftAdjoint_preserves_isProjectivelyCofibrant (chainMap D j) (stageAdj hR (D := D) j) hF
  exact MorphismProperty.comp_mem _ _ _ (hstep _ _ _ hLF)
    ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D.obj j) (A := V)).of_isIso _)

omit [SuccOrder J] [WellFoundedLT J] in
include allCofibrant productCof I_V hI in
private theorem chainStep_mem
    (hBij : ∀ j : J, Function.Bijective (D.map (homOfLE (bot_le : (⊥ : J) ≤ j))).obj)
    {j k : J} (u : j ⟶ k) (hstep : HasProjectiveUnit (D.map u))
    (hj : HasProjectiveUnit (chainMap D j))
    (F : EnrichedFunctorCategory V (D.obj ⊥) V) (hF : IsProjectivelyCofibrant F) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D.obj ⊥) (A := V)
      ((chainLeftKanDiagram hR (D := D) F).map u) := by
  have hres := restriction_preserves_projectiveCofibrations_of_hasProjectiveUnit hR allCofibrant
    productCof I_V hI (chainMap D j) (hBij j).2 hj
  exact MorphismProperty.comp_mem _ _ _ (hres _ (stageTrans_mem hR u hstep F hF))
    ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D.obj ⊥) (A := V)).of_isIso _)

omit [ModelCategory V] [SuccOrder J] [WellFoundedLT J] in
private theorem chainLeftKanDiagram_isWellOrderContinuous [D.IsWellOrderContinuous]
    (hBij : ∀ j : J, Function.Bijective (D.map (homOfLE (bot_le : (⊥ : J) ≤ j))).obj)
    (F : EnrichedFunctorCategory V (D.obj ⊥) V) :
    (chainLeftKanDiagram hR (D := D) F).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    let : OrderBot (Set.Iio m) :=
      { bot := ⟨⊥, Order.IsSuccLimit.bot_lt hm⟩
        bot_le _ := bot_le }
    have hS' := D.isColimitOfIsWellOrderContinuous m hm
    exact ⟨isColimit_chainLeftKanCocone hR ((Set.principalSegIio m).cocone D) hS'
      (fun k ↦ hBij k.1) F⟩

include hR allCofibrant productCof I_V hI in
/-- Statement `(2)` of HTT Proposition A.3.3.9 for the colimit leg of a well-order-continuous
chain of bijective-on-objects enriched functors whose successor steps satisfy `(2)`. -/
theorem hasProjectiveUnit_of_chain [D.IsWellOrderContinuous] (S : Cocone D) (hS : IsColimit S)
    (hBij : ∀ j : J, Function.Bijective (D.map (homOfLE (bot_le : (⊥ : J) ≤ j))).obj)
    (hstep : ∀ j : J, ¬IsMax j → HasProjectiveUnit (D.map (homOfLE (Order.le_succ j)))) :
    HasProjectiveUnit (S.ι.app ⊥) := by
  have hcont (F : EnrichedFunctorCategory V (D.obj ⊥) V) :=
    chainLeftKanDiagram_isWellOrderContinuous hR hBij F
  have hbot : HasProjectiveUnit (chainMap D ⊥) := by
    have : IsIso (chainMap D (⊥ : J)) := by
      change IsIso (D.map (𝟙 ⊥))
      rw [D.map_id]
      infer_instance
    exact hasProjectiveUnit_of_isIso _
  have hunit_of (j : J)
      (h : ∀ F : EnrichedFunctorCategory V (D.obj ⊥) V, IsProjectivelyCofibrant F →
        EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D.obj ⊥) (A := V)
          ((chainLeftKanDiagram hR (D := D) F).map (homOfLE (bot_le : (⊥ : J) ≤ j)))) :
      HasProjectiveUnit (chainMap D j) := by
    refine hasProjectiveUnit_of_adjunction (stageAdj hR (D := D) j) (fun F hF ↦ ?_)
    rw [← stageTrans_unit hR F (homOfLE (bot_le : (⊥ : J) ≤ j))]
    exact MorphismProperty.comp_mem _ _ _ (hbot _ _ F hF) (h F hF)
  let T0 (F : EnrichedFunctorCategory V (D.obj ⊥) V) :
      CategoryTheory.TransfiniteCompositionOfShape J ((chainLeftKanCocone hR S F).ι.app ⊥) :=
    { F := chainLeftKanDiagram hR (D := D) F
      isoBot := Iso.refl _
      isWellOrderContinuous := hcont F
      incl := (chainLeftKanCocone hR S F).ι
      isColimit := isColimit_chainLeftKanCocone hR S hS hBij F
      fac := by simp }
  have hP : ∀ j : J, ∀ F : EnrichedFunctorCategory V (D.obj ⊥) V, IsProjectivelyCofibrant F →
      EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D.obj ⊥) (A := V)
        ((chainLeftKanDiagram hR (D := D) F).map (homOfLE (bot_le : (⊥ : J) ≤ j))) := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      intro F hF
      let c : (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D.obj ⊥)
          (A := V)).TransfiniteCompositionOfShape (Set.Iic j)
          ((chainLeftKanDiagram hR (D := D) F).map (homOfLE (bot_le : (⊥ : J) ≤ j))) :=
        { toTransfiniteCompositionOfShape := (T0 F).iic j
          map_mem i hi := by
            obtain ⟨i', hi'⟩ := not_isMax_iff.1 hi
            have hlt : i.1 < j := lt_of_lt_of_le hi' i'.2
            have := chainStep_mem hR allCofibrant productCof I_V hI hBij
              (homOfLE (Order.le_succ i.1)) (hstep i.1 (not_isMax_of_lt hlt))
              (hunit_of i.1 (ih i.1 hlt)) F hF
            rw [← MorphismProperty.arrow_mk_mem_toSet_iff
              (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D.obj ⊥) (A := V))]
              at this ⊢
            have eq : Arrow.mk ((Set.initialSegIic j).monotone.functor.map
                (homOfLE (Order.le_succ i))) = Arrow.mk (homOfLE (Order.le_succ i.1)) :=
              Arrow.ext rfl (Set.Iic.coe_succ_of_not_isMax hi) rfl
            replace eq := congr((chainLeftKanDiagram hR (D := D) F).mapArrow.obj $eq)
            convert! this using 1 }
      exact MorphismProperty.transfiniteCompositionsOfShape_le _ _ _ c.mem
  refine hasProjectiveUnit_of_adjunction (topAdj hR S) (fun F hF ↦ ?_)
  rw [← stageCoconeTrans_unit hR S F ⊥]
  let c : (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D.obj ⊥)
      (A := V)).TransfiniteCompositionOfShape J ((chainLeftKanCocone hR S F).ι.app ⊥) :=
    { toTransfiniteCompositionOfShape := T0 F
      map_mem j hj := chainStep_mem hR allCofibrant productCof I_V hI hBij
        (homOfLE (Order.le_succ j)) (hstep j hj) (hunit_of j (hP j)) F hF }
  exact MorphismProperty.comp_mem _ _ _ (hbot _ _ F hF)
    (MorphismProperty.transfiniteCompositionsOfShape_le _ _ _ c.mem)

end Chain

/-- Statement `(2)` of HTT Proposition A.3.3.9 is stable under transfinite compositions of
bijective-on-objects enriched functors. -/
theorem hasProjectiveUnit_of_transfiniteComposition
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint) (allCofibrant : ∀ K : V, IsCofibrant K)
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    (I_V : MorphismProperty V) [IsSmall.{w} I_V] (hI : I_V.rlp = trivialFibrations V)
    {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {X Y : EnrichedCat.{w, u, w} V} {f : X ⟶ Y}
    (c : CategoryTheory.TransfiniteCompositionOfShape J f)
    (hBij : ∀ j : J, Function.Bijective (c.F.map (homOfLE (bot_le : (⊥ : J) ≤ j))).obj)
    (hstep : ∀ j : J, ¬IsMax j → HasProjectiveUnit (c.F.map (homOfLE (Order.le_succ j)))) :
    HasProjectiveUnit f := by
  have h := hasProjectiveUnit_of_chain hR allCofibrant productCof I_V hI (D := c.F)
    (Cocone.mk Y c.incl) c.isColimit hBij hstep
  let e : Arrow.mk (c.incl.app ⊥) ≅ Arrow.mk f :=
    Arrow.isoMk c.isoBot (Iso.refl _) (by
      have h := c.fac
      dsimp only [Arrow.mk_hom, Iso.refl_hom]
      rw [Category.comp_id]
      calc c.isoBot.hom ≫ f = c.isoBot.hom ≫ c.isoBot.inv ≫ c.incl.app ⊥ := by rw [h]
        _ = c.incl.app ⊥ := Iso.hom_inv_id_assoc _ _)
  let : HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V X V) := hasColimits_selfDiagrams' hR X
  exact hasProjectiveUnit_of_arrowIso e h (topAdj hR (Cocone.mk Y c.incl))

end TransfiniteUnit

/-! ### Section 4: Cell attachments and relative cell complexes of walking-arrow cells -/

section CellAttachment

open ObjectFirst

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  [IsLocallyPresentable.{w} V] [ModelCategory V]

omit [ModelCategory V] in
private theorem hasColimits_enrichedCat (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint) :
    HasColimitsOfSize.{w, w} (EnrichedCat.{w, u, w} V) := by
  let (Z : V) : PreservesColimitsOfSize.{w, w} (tensorLeft Z) :=
    (ihom.adjunction Z).leftAdjoint_preservesColimits
  let (Z : V) : PreservesColimitsOfSize.{w, w} (tensorRight Z) :=
    letI := hR Z; (Adjunction.ofIsLeftAdjoint (tensorRight Z)).leftAdjoint_preservesColimits
  let : IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} V) :=
    EnrichedCocompleteness.locallyPresentable
  infer_instance

section SingleCells

variable {ι : Type w} [LinearOrder ι] [WellFoundedLT ι]

noncomputable local instance : OrderBot (WithTop ι) := WellFoundedLT.toOrderBot _
noncomputable local instance : SuccOrder (WithTop ι) := SuccOrder.ofLinearWellFoundedLT _

omit [MonoidalClosed V] [IsLocallyPresentable.{w} V] [ModelCategory V] in
private theorem preservesWellOrderContinuous_underForget (X : EnrichedCat.{w, u, w} V) :
    PreservesWellOrderContinuousOfShape (WithTop ι) (Under.forget X) where
  preservesColimitsOfShape m hm := by
    let : OrderBot (Set.Iio m) :=
      { bot := ⟨⊥, hm.bot_lt⟩
        bot_le x := (bot_le : (⊥ : WithTop ι) ≤ x.1) }
    have : IsConnected (Set.Iio m) := isConnected_of_isInitial _ isInitialBot
    infer_instance

omit [MonoidalClosed V] [IsLocallyPresentable.{w} V] [ModelCategory V] in
/-- The single-cell stages of a `SingleCellRefinement` form a transfinite composition. -/
private noncomputable def singleCellTransfinite {X₁ X₂ : Discrete ι ⥤ EnrichedCat.{w, u, w} V}
    {τ : X₁ ⟶ X₂} {X Y : EnrichedCat.{w, u, w} V} {f : X ⟶ Y}
    (R : TransfiniteCoproduct.SingleCellRefinement τ f) :
    CategoryTheory.TransfiniteCompositionOfShape (WithTop ι)
      ((R.diagram ⋙ Under.forget X).map (homOfLE bot_le : (⊥ : WithTop ι) ⟶ ⊤)) where
  F := R.diagram ⋙ Under.forget X
  isoBot := Iso.refl _
  isWellOrderContinuous := by
    have := R.continuous
    have := preservesWellOrderContinuous_underForget (ι := ι) X
    infer_instance
  incl := (coconeOfDiagramTerminal isTerminalTop _).ι
  isColimit := colimitOfDiagramTerminal isTerminalTop _
  fac := by
    dsimp [coconeOfDiagramTerminal]
    rw [Category.id_comp]
    rfl

/-- A pushout of a coproduct of walking-arrow cells, refined into single-cell pushouts,
satisfies statement `(2)` of HTT Proposition A.3.3.9 and lies in the left class of the
Hom cells. -/
private theorem singleCells_hasProjectiveUnit
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint) (allCofibrant : ∀ K : V, IsCofibrant K)
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    (I_V : MorphismProperty V) [IsSmall.{w} I_V] (hI : I_V.rlp = trivialFibrations V)
    [HasColimitsOfSize.{w, w} (EnrichedCat.{w, u, w} V)]
    {I : Type w} {S T : I → V} (g : ∀ t, S t ⟶ T t) (hg : ∀ t, Cofibration (g t)) (π : ι → I)
    {X Y : EnrichedCat.{w, u, w} V} {f : X ⟶ Y}
    {a : colimit (Discrete.functor fun i ↦ walkingArrow.{w, w, u} (S (π i))) ⟶ X}
    {b : colimit (Discrete.functor fun i ↦ walkingArrow.{w, w, u} (T (π i))) ⟶ Y}
    (sq : IsPushout (colim.map (Discrete.natTrans fun i ↦ homCell g (π i.as))) a b f) :
    HasProjectiveUnit f ∧ (homCells g).rlp.llp f := by
  let : HasPushouts (EnrichedCat.{w, u, w} V) :=
    hasColimitsOfShape_of_equivalence (ULiftHomULiftCategory.equiv.{w, w} WalkingSpan).symm
  let R := TransfiniteCoproduct.singleCellRefinementOfPushout _ sq
  let T0 := singleCellTransfinite R
  have hβ (β : WithTop ι) (hβ : ¬IsMax β) : ∃ i : ι, (i : WithTop ι) = β :=
    WithTop.ne_top_iff_exists.1 (fun h ↦ hβ (h ▸ isMax_top))
  have hstep_llp (β : WithTop ι) (hβ' : ¬IsMax β) :
      (homCells g).rlp.llp (T0.F.map (homOfLE (Order.le_succ β))) := by
    obtain ⟨i, rfl⟩ := hβ β hβ'
    obtain ⟨l, r, hsq⟩ := R.isPushout i
    exact MorphismProperty.of_isPushout hsq.flip
      (MorphismProperty.le_llp_rlp _ _ (MorphismProperty.ofHoms.mk (π i)))
  have hstep_hpu (β : WithTop ι) (hβ' : ¬IsMax β) :
      HasProjectiveUnit (T0.F.map (homOfLE (Order.le_succ β))) := by
    obtain ⟨i, rfl⟩ := hβ β hβ'
    obtain ⟨l, r, hsq⟩ := R.isPushout i
    intro L adj F hF
    have := hg (π i)
    exact walkingAttachment_unit_projectiveCofibration hR allCofibrant productCof I_V hI
      (g (π i)) l hsq adj hF
  let Tllp : ((homCells g).rlp.llp).TransfiniteCompositionOfShape (WithTop ι)
      ((R.diagram ⋙ Under.forget X).map (homOfLE bot_le : (⊥ : WithTop ι) ⟶ ⊤)) :=
    { toTransfiniteCompositionOfShape := T0
      map_mem := hstep_llp }
  have hBij (j : WithTop ι) :
      Function.Bijective (T0.F.map (homOfLE (bot_le : (⊥ : WithTop ι) ≤ j))).obj :=
    homCells_left_obj_bijective _ g
      (MorphismProperty.transfiniteCompositionsOfShape_le _ _ _ (Tllp.iic j).mem)
  have hpu := hasProjectiveUnit_of_transfiniteComposition hR allCofibrant productCof I_V hI
    T0 hBij hstep_hpu
  have hllp := MorphismProperty.transfiniteCompositionsOfShape_le _ _ _ Tllp.mem
  let e : Arrow.mk ((R.diagram ⋙ Under.forget X).map
      (homOfLE bot_le : (⊥ : WithTop ι) ⟶ ⊤)) ≅ Arrow.mk f :=
    Arrow.isoMk ((Under.forget X).mapIso R.initial.symm) ((Under.forget X).mapIso R.terminal) (by
      dsimp
      calc R.initial.inv.right ≫ f
          = R.initial.inv.right ≫
              (R.initial.hom ≫ R.diagram.map (homOfLE bot_le : (⊥ : WithTop ι) ⟶ ⊤) ≫
                R.terminal.hom).right := by rw [R.endMap]
        _ = (R.diagram.map (homOfLE bot_le : (⊥ : WithTop ι) ⟶ ⊤)).right ≫
              R.terminal.hom.right := by
            rw [Under.comp_right, Under.comp_right, ← Category.assoc, ← Under.comp_right,
              Iso.inv_hom_id, Under.id_right, Category.id_comp])
  let : HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V X V) := hasColimits_selfDiagrams' hR X
  exact ⟨hasProjectiveUnit_of_arrowIso e hpu
      (extensionLeftAdjunction selfEnrichedTensors (selfEnrichedCotensors hR) _),
    (((homCells g).rlp.llp).arrow_mk_iso_iff e).1 hllp⟩

end SingleCells

/-- Statement `(2)` of HTT Proposition A.3.3.9 for one cell-attachment step built from the
walking-arrow Hom generators `[1]_S → [1]_{S'}` (pushout of a coproduct of cells). -/
theorem attachCells_hasProjectiveUnit
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint) (allCofibrant : ∀ K : V, IsCofibrant K)
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    (I_V : MorphismProperty V) [IsSmall.{w} I_V] (hI : I_V.rlp = trivialFibrations V)
    {I : Type w} {S T : I → V} (g : ∀ t, S t ⟶ T t) (hg : ∀ t, Cofibration (g t))
    {X Y : EnrichedCat.{w, u, w} V} {f : X ⟶ Y} (c : AttachCells.{w} (homCell g) f) :
    HasProjectiveUnit f ∧ (homCells g).rlp.llp f := by
  let := hasColimits_enrichedCat hR
  obtain ⟨_, _⟩ := exists_wellFoundedLT c.ι
  let τ : (Discrete.functor fun i : c.ι ↦ walkingArrow.{w, w, u} (S (c.π i))) ⟶
      Discrete.functor fun i : c.ι ↦ walkingArrow.{w, w, u} (T (c.π i)) :=
    Discrete.natTrans fun i ↦ homCell g (c.π i.as)
  let e₁ : colimit (Discrete.functor fun i : c.ι ↦ walkingArrow.{w, w, u} (S (c.π i))) ≅
      c.cofan₁.pt := colimit.isoColimitCocone ⟨c.cofan₁, c.isColimit₁⟩
  let e₂ : colimit (Discrete.functor fun i : c.ι ↦ walkingArrow.{w, w, u} (T (c.π i))) ≅
      c.cofan₂.pt := colimit.isoColimitCocone ⟨c.cofan₂, c.isColimit₂⟩
  have hτ : colim.map τ ≫ e₂.hom = e₁.hom ≫ c.m := by
    apply colimit.hom_ext
    rintro ⟨i⟩
    simp only [colim_map, e₁, e₂, colimit.isoColimitCocone_ι_hom_assoc]
    rw [ι_colimMap_assoc, colimit.isoColimitCocone_ι_hom]
    exact (c.hm i).symm
  have sq : IsPushout (colim.map τ) (e₁.hom ≫ c.g₁) (e₂.hom ≫ c.g₂) f :=
    c.isPushout.flip.of_iso e₁.symm e₂.symm (Iso.refl _) (Iso.refl _)
      (by
        simp only [Iso.symm_hom]
        rw [Iso.eq_inv_comp, ← reassoc_of% hτ, Iso.hom_inv_id, Category.comp_id])
      (by simp) (by simp) (by simp)
  exact singleCells_hasProjectiveUnit hR allCofibrant productCof I_V hI g hg c.π sq

/-- Statement `(2)` of HTT Proposition A.3.3.9 for a relative cell complex built from the
walking-arrow Hom generators. -/
theorem relativeCellComplex_hasProjectiveUnit
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint) (allCofibrant : ∀ K : V, IsCofibrant K)
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    (I_V : MorphismProperty V) [IsSmall.{w} I_V] (hI : I_V.rlp = trivialFibrations V)
    {I : Type w} {S T : I → V} (g : ∀ t, S t ⟶ T t) (hg : ∀ t, Cofibration (g t))
    {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {X Y : EnrichedCat.{w, u, w} V} {k : X ⟶ Y}
    (c : RelativeCellComplex.{w} (fun _ : J ↦ homCell g) k) :
    HasProjectiveUnit k ∧ (homCells g).rlp.llp k := by
  have hstep (j : J) (hj : ¬IsMax j) :=
    attachCells_hasProjectiveUnit hR allCofibrant productCof I_V hI g hg (c.attachCells j hj)
  let Tllp : ((homCells g).rlp.llp).TransfiniteCompositionOfShape J k :=
    { toTransfiniteCompositionOfShape := c.toTransfiniteCompositionOfShape
      map_mem j hj := (hstep j hj).2 }
  have hBij (j : J) : Function.Bijective (c.F.map (homOfLE (bot_le : (⊥ : J) ≤ j))).obj :=
    homCells_left_obj_bijective _ g
      (MorphismProperty.transfiniteCompositionsOfShape_le _ _ _ (Tllp.iic j).mem)
  exact ⟨hasProjectiveUnit_of_transfiniteComposition hR allCofibrant productCof I_V hI
      c.toTransfiniteCompositionOfShape hBij (fun j hj ↦ (hstep j hj).1),
    MorphismProperty.transfiniteCompositionsOfShape_le _ _ _ Tllp.mem⟩

end CellAttachment

/-! ### Section 5: The object-adjoining leg and the main theorem -/

section MainTheorem

open ObjectFirst

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  [IsLocallyPresentable.{w} V] [ModelCategory V]

omit [IsLocallyPresentable.{w} V] [ModelCategory V] in
/-- Maps into an internal hom out of an initial object are all equal. -/
private theorem eHom_ext_of_isInitial (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint)
    {a b K : V} (ha : IsInitial a) (φ ψ : K ⟶ (ihom a).obj b) : φ = ψ := by
  have hI : IsInitial (a ⊗ K) := ha.isInitialObj (tensorRight K) _
  apply ((ihom.adjunction a).homEquiv K b).symm.injective
  exact hI.hom_ext _ _

omit [IsLocallyPresentable.{w} V] in
/-- A diagram all of whose values are initial objects is projectively cofibrant. -/
private theorem isProjectivelyCofibrant_of_isInitial_components
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint) {C : EnrichedCat.{w, u, w} V}
    (P : EnrichedFunctorCategory V C V) (hP : ∀ x : C, IsInitial (P.toEnrichedFunctor.obj x)) :
    IsProjectivelyCofibrant P := by
  have hPI : IsInitial P := IsInitial.ofUniqueHom
    (fun G ↦ homOfOrdinaryComponents (fun x ↦ (hP x).to _)
      (fun x _ ↦ eHom_ext_of_isInitial hR (hP x) _ _))
    (fun _ _ ↦ ordinaryComponent_ext (fun x ↦ (hP x).hom_ext _ _))
  intro I₀ hI₀
  have : IsIso (hI₀.to P) := ⟨⟨hPI.to I₀, hI₀.hom_ext _ _, hPI.hom_ext _ _⟩⟩
  exact (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)).of_isIso _

/-- Statement `(2)` of HTT Proposition A.3.3.9 for an enriched functor that is an isomorphism
on every Hom object (for instance the inclusion of a summand of an enriched coproduct). -/
theorem hasProjectiveUnit_of_isIso_map
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint)
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    (I_V : MorphismProperty V) [IsSmall.{w} I_V] (hI : I_V.rlp = trivialFibrations V)
    {C D : EnrichedCat.{w, u, w} V} (f : C ⟶ D) (hf : ∀ x y : C, IsIso (f.map x y)) :
    HasProjectiveUnit f := by
  intro L adj F hF
  refine unit_projectiveCofibration_of_representableUnit hR productCof I_V hI f (fun x ↦ ?_) adj hF
  have (y : C) : IsIso (component
      (WalkingRightModule.enrichedRepresentableUnit (WalkingRightModule.toOver f) x) y) := by
    rw [WalkingRightModule.enrichedRepresentableUnit_component]
    exact hf x y
  have := isIso_of_components
    (WalkingRightModule.enrichedRepresentableUnit (WalkingRightModule.toOver f) x)
  exact (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := V)).of_isIso _

omit [ModelCategory V] in
/-- The object-adjoining leg `old G : A ⟶ adjoined G` is an isomorphism on Hom objects. -/
theorem isIso_old_map (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint)
    {A B : EnrichedCat.{w, u, w} V} (G : A ⟶ B) (x y : A) :
    IsIso ((old G).map x y) := by
  change IsIso (eqToHom (EnrichedCoproducts.hom_same (objectFamily G) none x y).symm)
  infer_instance

/-- Every representable diagram of `adjoined G` restricts along `old G` to a projectively
cofibrant diagram: old objects give representables, new objects give initial diagrams. -/
theorem isProjectivelyCofibrant_restriction_old_representable
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint) (allCofibrant : ∀ K : V, IsCofibrant K)
    {A B : EnrichedCat.{w, u, w} V} (G : A ⟶ B) (X : adjoined G) :
    IsProjectivelyCofibrant ((restriction V (old G)).obj (representableDiagram X)) := by
  let : IsCofibrant (𝟙_ V) := allCofibrant _
  rcases X with ⟨_ | b, p⟩
  · have (y : A) : IsIso (component
        (WalkingRightModule.enrichedRepresentableUnit (WalkingRightModule.toOver (old G)) p) y) := by
      rw [WalkingRightModule.enrichedRepresentableUnit_component]
      exact isIso_old_map hR G p y
    have := isIso_of_components
      (WalkingRightModule.enrichedRepresentableUnit (WalkingRightModule.toOver (old G)) p)
    exact (isProjectivelyCofibrant_representableDiagram p).of_iso
      (asIso (WalkingRightModule.enrichedRepresentableUnit (WalkingRightModule.toOver (old G)) p))
  · refine isProjectivelyCofibrant_of_isInitial_components hR _ (fun y ↦ ?_)
    change IsInitial (EnrichedCoproducts.hom (objectFamily G) ⟨some b, p⟩ ⟨none, y⟩)
    exact EnrichedCoproducts.homInitial (objectFamily G) (i := some b) (j := none) p y (by simp)

/-- Statement `(1)` of HTT Proposition A.3.3.9 for the object-adjoining leg `old G`. -/
theorem restriction_old_preserves_projectiveCofibrations (allCofibrant : ∀ K : V, IsCofibrant K)
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint)
    {A₀ B : EnrichedCat.{w, u, w} V} (G : A₀ ⟶ B)
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    [ModelCategory A] [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (hT : ∀ ⦃X Y : A⦄ ⦃K L : V⦄ (i : X ⟶ Y) (j : K ⟶ L) (P : T.tensorBifunctor.PushoutObjObj i j),
      cofibrations A i → cofibrations V j → cofibrations A P.ι)
    (I_A : MorphismProperty A) [IsSmall.{w} I_A] (hI : I_A.rlp = trivialFibrations A) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := adjoined G) (A := A) ≤
      (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := A₀) (A := A)).inverseImage
        (restriction A (old G)) := by
  let : HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V A₀ V) := hasColimits_selfDiagrams' hR A₀
  exact restriction_preserves_projectiveCofibrations_of_representable (old G)
    (isProjectivelyCofibrant_restriction_old_representable hR allCofibrant G) T S hT I_A hI

/-- **HTT Proposition A.3.3.9.** Let `V` be an excellent model category (here: locally
presentable, monoidal closed with right tensor adjoints, every object cofibrant, the
pushout-product axiom, a small set `I_V` generating trivial fibrations, and the A.3.2.4 model
structure on `EnrichedCat V` whose cofibrations are generated by the Hom cells of the
cofibrations `g` together with the object-adjoining map) and let `f : C ⟶ D` be a cofibration
of small `V`-enriched categories. Then both statements hold:
1. for every combinatorial `V`-enriched model category `A`, `f^* : A^D ⥤ A^C` preserves
   projective cofibrations;
2. for every projectively cofibrant `F : V^C`, the unit `F ⟶ f^* f_! F` is a projective
   cofibration. -/
theorem cofibration_pullback_projective
    (hR : ∀ K : V, (tensorRight K).IsLeftAdjoint) (allCofibrant : ∀ K : V, IsCofibrant K)
    (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom →
      Cofibration (P □ Q).hom)
    (I_V : MorphismProperty V) [IsSmall.{w} I_V] (hI : I_V.rlp = trivialFibrations V)
    {I : Type w} {S T : I → V} (g : ∀ t, S t ⟶ T t) (hg : ∀ t, Cofibration (g t))
    [ModelCategory (EnrichedCat.{w, u, w} V)]
    (hE : cofibrations (EnrichedCat.{w, u, w} V) = weakSaturation.{w} (mixedGenerators g))
    {C D : EnrichedCat.{w, u, w} V} (f : C ⟶ D) [Cofibration f] :
    (∀ {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
      [ModelCategory A] [IsLocallyPresentable.{w} A]
      (T_A : EnrichedTensors V A) (_ : EnrichedCotensors V A)
      (_ : ∀ ⦃X Y : A⦄ ⦃K L : V⦄ (i : X ⟶ Y) (j : K ⟶ L)
        (P : T_A.tensorBifunctor.PushoutObjObj i j),
        cofibrations A i → cofibrations V j → cofibrations A P.ι)
      (I_A : MorphismProperty A) [IsSmall.{w} I_A] (_ : I_A.rlp = trivialFibrations A),
      EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := D) (A := A) ≤
        (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)).inverseImage
          (restriction A f)) ∧
    HasProjectiveUnit f := by
  let := hasColimits_enrichedCat hR
  let (Z : V) : PreservesColimitsOfSize.{w, w} (tensorLeft Z) :=
    (ihom.adjunction Z).leftAdjoint_preservesColimits
  let (Z : V) : PreservesColimitsOfSize.{w, w} (tensorRight Z) :=
    letI := hR Z; (Adjunction.ofIsLeftAdjoint (tensorRight Z)).leftAdjoint_preservesColimits
  let : IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} V) :=
    EnrichedCocompleteness.locallyPresentable
  let : IsCofibrant (𝟙_ V) := allCofibrant _
  obtain ⟨-, -, hBijRem, κ, _, _, E, k, c, r, hil, hrl, hkr, -, -, -, -, -, -⟩ :=
    objectFirst_presentation f g hE
  have hk := (relativeCellComplex_hasProjectiveUnit hR allCofibrant productCof I_V hI g hg c).1
  -- The remaining leg is a retract of `k` under `adjoined f`.
  have hik : remaining f ≫ r.i.right = k := by
    have h := r.i.w
    simp only [Arrow.mk_hom, hil] at h
    rw [← h]
    exact Category.id_comp k
  have hip : r.i.right ≫ r.r.right = 𝟙 _ := by
    simp
  let T_V := selfEnrichedTensors (V := V)
  let S_V := selfEnrichedCotensors hR
  let : HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V C V) := hasColimits_selfDiagrams' hR C
  let : HasColimitsOfSize.{w, w} (EnrichedFunctorCategory V (adjoined f) V) :=
    hasColimits_selfDiagrams' hR _
  have hRem : HasProjectiveUnit (remaining f) :=
    hasProjectiveUnit_retract_idLeft r.i.right r.r.right hik hkr hip
      (extensionLeftAdjunction T_V S_V (remaining f)) (extensionLeftAdjunction T_V S_V k) hk
  have hOld : HasProjectiveUnit (old f) :=
    hasProjectiveUnit_of_isIso_map hR productCof I_V hI (old f) (isIso_old_map hR f)
  have hOldRes := restriction_old_preserves_projectiveCofibrations allCofibrant hR f T_V S_V
    (fun _ _ _ _ i j P hi hj ↦ selfEnrichedTensors_pushoutCofibration productCof i j P hi hj)
    I_V hI
  refine ⟨?_, ?_⟩
  · intro A _ _ _ _ T_A S_A hT I_A _ hI_A φ_src φ_tgt φ hφ
    have h₁ := restriction_preserves_projectiveCofibrations_of_unit (remaining f) hBijRem.2
      (extensionLeftAdjunction T_V S_V (remaining f)) (fun F hF ↦ hRem _ _ F hF) T_A S_A hT I_A hI_A
      _ hφ
    have h₂ := restriction_old_preserves_projectiveCofibrations allCofibrant hR f T_A S_A hT I_A
      hI_A _ h₁
    exact ((EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := C) (A := A)).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (restrictionCompEqIso A (old_remaining f)) (Arrow.mk φ))).1 h₂
  · have h := hasProjectiveUnit_comp (old f) (remaining f) hOldRes hOld hRem
      (extensionLeftAdjunction T_V S_V (old f)) (extensionLeftAdjunction T_V S_V (remaining f))
    rwa [old_remaining] at h

end MainTheorem

end HigherToposTheory.EnrichedModel
