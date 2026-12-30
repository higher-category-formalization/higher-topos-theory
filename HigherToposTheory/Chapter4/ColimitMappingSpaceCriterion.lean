module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.FatUndercategoryFibres
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter4.Idempotents
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The mapping-space criterion for a colimit

[HTT Lemma 4.2.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275),
printed p. 257. The two restrictions of an extension of the whole cone give
the comparison at each specified target vertex. The strict fiber at the apex
is the left mapping space. At the other end the fat strict fiber is the
cylinder mapping space into the constant diagram. A family of maps out of
the apex extends the actual natural-transformation edge in the functor
simplicial set, with the long leg computing the comparison.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse KanHomotopyCategory
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rlp_monomorphisms_of_fibration_of_homotopyInverse)

universe u

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-- The restriction of a cone to its diagram. -/
abbrev colimitConeDiagram (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) : K ⟶ C :=
  simplicialJoinInl K Δ[0] ≫ q

/-- The specified vertex at which a cone ends. -/
abbrev colimitConeApex (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) : C _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ q)

/-- The chosen cone as a vertex of the undercategory of its diagram. -/
abbrev colimitConeVertex (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialUndercategory (colimitConeDiagram q)) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv (colimitConeDiagram q)).symm ⟨q, rfl⟩

private theorem coneVertex_homEquiv (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialUndercategoryHomEquiv (colimitConeDiagram q) Δ[0]
      (SSet.const (colimitConeVertex q))).val = q := by
  unfold colimitConeVertex
  rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_symm_zero,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem coneJoinAssoc_naturality (A B : SSet.{u}) {T U : SSet.{u}} (i : T ⟶ U) :
    simplicialJoinBifunctor.map (𝟙 (simplicialJoin A B) ×ₘ i) ≫
        (simplicialJoinAssocIso A B U).hom =
      (simplicialJoinAssocIso A B T).hom ≫ simplicialJoinBifunctor.map
        (𝟙 A ×ₘ simplicialJoinBifunctor.map (𝟙 B ×ₘ i)) := by
  rw [← simplicialJoin_map_id A B]
  exact simplicialJoinAssocIso_naturality (𝟙 A) (𝟙 B) i

set_option backward.isDefEq.respectTransparency false in
private def coneExtensionsEquiv (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (T : SSet.{u}) :
    (T ⟶ simplicialUndercategory (SSet.const (colimitConeVertex q) : Δ[0] ⟶ _)) ≃
      (T ⟶ simplicialUndercategory q) := by
  let P := (Δ[0] : SSet.{u})
  let p := colimitConeDiagram q
  let c := (SSet.const (colimitConeVertex q) : P ⟶ simplicialUndercategory p)
  let I := simplicialJoinAssocIso K P T
  let outer := simplicialUndercategoryHomEquiv c T
  let inner := simplicialUndercategoryHomEquiv p (simplicialJoin P T)
  let whole := simplicialUndercategoryHomEquiv q T
  have hface : simplicialJoinInl K (simplicialJoin P T) ≫ I.inv =
      simplicialJoinInl K P ≫ simplicialJoinInl (simplicialJoin K P) T :=
    inl_simplicialJoinAssocIso_inv K P T
  refine outer.trans (Equiv.trans ?_ whole.symm)
  refine
    { toFun := fun f ↦ ⟨I.hom ≫ (inner f.val).val, ?_⟩
      invFun := fun f ↦ ⟨inner.symm ⟨I.inv ≫ f.val, by
        rw [← Category.assoc, hface, Category.assoc, f.property]⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [← Category.assoc, inl_simplicialJoinAssocIso_hom,
      ← simplicialUndercategoryHomEquiv_naturality, f.property]
    exact coneVertex_homEquiv q
  · apply (simplicialUndercategoryHomEquiv p P).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    rw [← Category.assoc, ← inl_simplicialJoinAssocIso_hom, Category.assoc]
    change simplicialJoinInl (simplicialJoin K P) T ≫ I.hom ≫ I.inv ≫ f.val = _
    rw [Iso.hom_inv_id_assoc]
    exact f.property.trans (coneVertex_homEquiv q).symm
  · intro f
    apply Subtype.ext
    apply inner.injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    change I.inv ≫ I.hom ≫ (inner f.val).val = (inner f.val).val
    rw [Iso.inv_hom_id_assoc]
  · intro f
    apply Subtype.ext
    change I.hom ≫ (inner (inner.symm ⟨I.inv ≫ f.val, _⟩)).val = f.val
    rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem coneExtensionsEquiv_probe (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    {T : SSet.{u}} (f : T ⟶ simplicialUndercategory (SSet.const (colimitConeVertex q) : Δ[0] ⟶ _)) :
    (simplicialUndercategoryHomEquiv q T (coneExtensionsEquiv q T f)).val =
      (simplicialJoinAssocIso K Δ[0] T).hom ≫
        (simplicialUndercategoryHomEquiv (colimitConeDiagram q) _
          (simplicialUndercategoryHomEquiv (SSet.const (colimitConeVertex q)) T f).val).val := by
  simp only [coneExtensionsEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coneExtensionsEquiv_naturality (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    {T U : SSet.{u}} (i : T ⟶ U)
    (f : U ⟶ simplicialUndercategory (SSet.const (colimitConeVertex q) : Δ[0] ⟶ _)) :
    coneExtensionsEquiv q T (i ≫ f) = i ≫ coneExtensionsEquiv q U f := by
  apply (simplicialUndercategoryHomEquiv q T).injective
  apply Subtype.ext
  simp only [coneExtensionsEquiv_probe, simplicialUndercategoryHomEquiv_naturality]
  rw [← Category.assoc, ← Category.assoc, coneJoinAssoc_naturality]

/-- Reassociation identifies extensions of the chosen whole cone with the
undercategory of that cone vertex. -/
def colimitConeExtensionsIso (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategory (SSet.const (colimitConeVertex q) : Δ[0] ⟶ _) ≅
      simplicialUndercategory q := by
  let A := simplicialUndercategory (SSet.const (colimitConeVertex q) : Δ[0] ⟶ _)
  let B := simplicialUndercategory q
  let e := coneExtensionsEquiv q A
  let e' := coneExtensionsEquiv q B
  let f := e (𝟙 _)
  let g := e'.symm (𝟙 _)
  have hg : e' g = 𝟙 _ := e'.apply_symm_apply _
  refine ⟨f, g, ?_, ?_⟩
  · apply e.injective
    exact (coneExtensionsEquiv_naturality q f g).trans (by rw [hg, Category.comp_id])
  · exact (coneExtensionsEquiv_naturality q g (𝟙 _)).symm.trans (by rw [Category.comp_id]; exact hg)

/-- Under reassociation, the undercategory projection restricts an extension
of the whole cone to the diagram. -/
theorem colimitConeExtensionsIso_restriction (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    (colimitConeExtensionsIso q).hom ≫
      simplicialUndercategoryChange (r := colimitConeDiagram q) q (simplicialJoinInl K Δ[0])
        (𝟙 C) (by rw [Category.comp_id]) =
      simplicialUndercategoryProjection (SSet.const (colimitConeVertex q) : Δ[0] ⟶ _) := by
  let T := simplicialUndercategory (SSet.const (colimitConeVertex q) : Δ[0] ⟶ _)
  apply (simplicialUndercategoryHomEquiv (colimitConeDiagram q) T).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]
  change simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 T) ≫
      (simplicialUndercategoryHomEquiv q T (coneExtensionsEquiv q T (𝟙 T))).val = _
  rw [coneExtensionsEquiv_probe, ← Category.assoc, mapInl_simplicialJoinAssocIso_hom,
    ← simplicialUndercategoryHomEquiv_naturality, ← simplicialUndercategoryProjection_homEquiv,
    Category.id_comp]

/-- Being colimiting is equivalent to trivial Kan fibrancy of the restriction
from extensions of the whole cone to extensions of its diagram. -/
theorem isColimitDiagram_iff_trivialKanFibrations_coneRestriction
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram q ↔ trivialKanFibrations
      (simplicialUndercategoryChange (r := colimitConeDiagram q) q (simplicialJoinInl K Δ[0])
        (𝟙 C) (by rw [Category.comp_id])) := by
  rw [IsColimitDiagram, isInfinityColimit_iff_trivialKanFibrations,
    ← colimitConeExtensionsIso_restriction q, trivialKanFibrations_eq_rlp_monomorphisms]
  exact MorphismProperty.cancel_left_of_respectsIso _ _ _

private theorem homotopyInverse_comp_iff {A B D : SSet.{u}} [A.KanComplex] [B.KanComplex]
    [D.KanComplex] (f : A ⟶ B) (g : B ⟶ D) (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (f ≫ g) ↔ HasSimplicialHomotopyInverse g := by
  let A' : KanHomotopyCategory := ⟨A, inferInstance⟩
  let B' : KanHomotopyCategory := ⟨B, inferInstance⟩
  let D' : KanHomotopyCategory := ⟨D, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := A') (Y := B') f) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A') (Y := B') f).2 hf
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A') (Y := D'),
    ← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := B') (Y := D'),
    KanHomotopyCategory.classOf_comp (X := A') (Y := B') (Z := D') f g]
  exact isIso_comp_left_iff _ _

set_option backward.isDefEq.respectTransparency false in
/-- The strict-fiber form of the colimit criterion, using the actual
restriction from extensions of the whole cone. -/
theorem isColimitDiagram_iff_coneFiberRestriction [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram q ↔ ∀ y : C _⦋0⦌, HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberRestrict q (simplicialJoinInl K Δ[0]) (SSet.const y)) := by
  rw [isColimitDiagram_iff_trivialKanFibrations_coneRestriction, trivialKanFibrations_eq_rlp_monomorphisms]
  let i := simplicialJoinInl K (Δ[0] : SSet.{u})
  let p := colimitConeDiagram q
  let r := simplicialUndercategoryChange (r := p) q i (𝟙 C) (by rw [Category.comp_id])
  have : Mono i := LeanFormalizations.Quasicategories.mono_inl _ _
  constructor
  · intro hr y
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      ((monomorphisms SSet.{u}).rlp.of_isPullback
        (isPullback_simplicialUndercategoryFiberRestrict q i (SSet.const y)).flip hr)
  · intro h
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    apply trivialKanFibrations_of_isLeftFibration_of_contractibleFibers _
      (isLeftFibration_simplicialUndercategoryRestrict i q)
    intro v
    let y := SSet.yonedaEquiv (v ≫ simplicialUndercategoryProjection p)
    let w := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
    have hw : v ≫ simplicialUndercategoryProjection p = w := by
      dsimp only [w, y]
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    let k : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p w := pullback.lift v (𝟙 _) (by
      simpa only [Category.id_comp] using hw)
    let m := simplicialUndercategoryFiberRestrict q i w
    have hm : (monomorphisms SSet.{u}).rlp m := by
      let : (simplicialUndercategoryFiber q w).KanComplex := kanComplex_simplicialUndercategoryFiber q w
      let : (simplicialUndercategoryFiber p w).KanComplex := kanComplex_simplicialUndercategoryFiber p w
      let : HomotopicalAlgebra.Fibration m := fibration_simplicialUndercategoryFiberRestrict q i w
      obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ := h y
      exact rlp_monomorphisms_of_fibration_of_homotopyInverse m g H H'
    have hpb := (isPullback_simplicialUndercategoryFiberRestrict q i w).flip
    have hpull := (IsPullback.of_hasPullback m k)
    have ht := hpull.paste_horiz hpb
    have hv : k ≫ pullback.fst (simplicialUndercategoryProjection p) w = v := pullback.lift_fst _ _ _
    rw [hv] at ht
    have hpr : (monomorphisms SSet.{u}).rlp (pullback.snd r v) := by
      rw [← ht.isoPullback_inv_snd]
      exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (MorphismProperty.of_isIso _ _)
        ((monomorphisms SSet.{u}).rlp.of_isPullback hpull hm)
    let : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [show terminal.from (pullback r v) = pullback.snd r v ≫ terminal.from _ from
      terminalIsTerminal.hom_ext _ _]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hpr (MorphismProperty.of_isIso _ _)

/-- Extensions of a cone to a specified target vertex restrict to its apex by
a trivial Kan fibration. -/
theorem trivialKanFibrations_coneApexFiberRestriction [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌) :
    trivialKanFibrations
      (simplicialUndercategoryFiberRestrict q (simplicialJoinInr K Δ[0]) (SSet.const y)) :=
  trivialKanFibrations_simplicialUndercategoryFiberRestrict q _
    (isRightAnodyne_simplicialRightConePoint K) (SSet.const y)

private theorem exists_coneApexFiberSection [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌) :
    ∃ s, s ≫ simplicialUndercategoryFiberRestrict q (simplicialJoinInr K Δ[0]) (SSet.const y) = 𝟙 _ := by
  have h := trivialKanFibrations_coneApexFiberRestriction q y
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms h
  exact ⟨s, hs⟩

/-- A section of the strict fiber restriction to the apex. It extends a family
of maps out of the apex across the specified cone, keeping its target. -/
def colimitConeApexFiberSection [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌) :
    simplicialUndercategoryFiber (simplicialJoinInr K Δ[0] ≫ q) (SSet.const y) ⟶
      simplicialUndercategoryFiber q (SSet.const y) :=
  Classical.choose (exists_coneApexFiberSection q y)

@[reassoc (attr := simp)]
theorem colimitConeApexFiberSection_restriction [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌) :
    colimitConeApexFiberSection q y ≫
      simplicialUndercategoryFiberRestrict q (simplicialJoinInr K Δ[0]) (SSet.const y) = 𝟙 _ :=
  Classical.choose_spec (exists_coneApexFiberSection q y)

/-- Composition with a specified cone in the strict-fiber model. Extend the
map out of the apex and restrict the result to the diagram. -/
def colimitConeFiberComposition [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌) :
    simplicialUndercategoryFiber (simplicialJoinInr K Δ[0] ≫ q) (SSet.const y) ⟶
      simplicialUndercategoryFiber (colimitConeDiagram q) (SSet.const y) :=
  colimitConeApexFiberSection q y ≫
    simplicialUndercategoryFiberRestrict q (simplicialJoinInl K Δ[0]) (SSet.const y)

private theorem homotopyInverse_of_section {A B : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (f : A ⟶ B) (s : B ⟶ A) (hs : s ≫ f = 𝟙 B) (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse s := by
  let A' : KanHomotopyCategory := ⟨A, inferInstance⟩
  let B' : KanHomotopyCategory := ⟨B, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := A') (Y := B') f) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A') (Y := B') f).2 hf
  apply (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := B') (Y := A') s).1
  apply (isIso_comp_right_iff _ (KanHomotopyCategory.classOf (X := A') (Y := B') f)).1
  rw [← KanHomotopyCategory.classOf_comp (X := B') (Y := A') (Z := B'), hs,
    KanHomotopyCategory.classOf_id]
  infer_instance

/-- A specified cone is colimiting exactly when composition with it is a
homotopy equivalence at each target, in the strict-fiber models. -/
theorem isColimitDiagram_iff_hasSimplicialHomotopyInverse_coneFiberComposition [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram q ↔ ∀ y : C _⦋0⦌,
      HasSimplicialHomotopyInverse (colimitConeFiberComposition q y) := by
  rw [isColimitDiagram_iff_coneFiberRestriction]
  apply forall_congr'
  intro y
  let w := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let : (simplicialUndercategoryFiber q w).KanComplex := kanComplex_simplicialUndercategoryFiber q w
  let : (simplicialUndercategoryFiber (simplicialJoinInr K Δ[0] ≫ q) w).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ w
  let : (simplicialUndercategoryFiber (colimitConeDiagram q) w).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ w
  have hApex := hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    ((trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_coneApexFiberRestriction q y))
  have hSection := homotopyInverse_of_section _ _ (colimitConeApexFiberSection_restriction q y) hApex
  exact (homotopyInverse_comp_iff (colimitConeApexFiberSection q y) _ hSection).symm

section MappingToConstant

open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (cylinderMappingFiber cylinderMappingFiberHomEquiv
  cylinderMappingFiberHomEquiv_naturality leftCylinderEndpoint)

private def fatConeFiberHomEquiv (p : K ⟶ C) (y : C _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ fatUndercategoryFiber p (SSet.const y)) ≃
      { f : fatJoin K T ⟶ C // fatJoinInl K T ≫ f = p ∧ fatJoinInr K T ≫ f = SSet.const y } where
  toFun g := ⟨(fatUndercategoryHomEquiv p T (g ≫ pullback.fst _ _)).val,
    (fatUndercategoryHomEquiv p T (g ≫ pullback.fst _ _)).property, by
      rw [← fatUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
        ← Category.assoc, SSet.comp_const]⟩
  invFun f := pullback.lift ((fatUndercategoryHomEquiv p T).symm ⟨f.val, f.property.1⟩)
    (SSet.stdSimplex.isTerminalObj₀.from T) (by
      rw [fatUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, f.property.2, SSet.comp_const])
  left_inv g := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply (fatUndercategoryHomEquiv p T).injective
      rw [Equiv.apply_symm_apply]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv f := by
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst, Equiv.apply_symm_apply]

private theorem fatConeFiberHomEquiv_naturality (p : K ⟶ C) (y : C _⦋0⦌)
    {T U : SSet.{u}} (k : T ⟶ U) (f : U ⟶ fatUndercategoryFiber p (SSet.const y)) :
    (fatConeFiberHomEquiv p y T (k ≫ f)).val =
      fatJoin.map (𝟙 K) k ≫ (fatConeFiberHomEquiv p y U f).val := by
  change (fatUndercategoryHomEquiv p T ((k ≫ f) ≫ pullback.fst _ _)).val = _
  rw [Category.assoc, fatUndercategoryHomEquiv_naturality]
  rfl

/-- The vertices naming the original and constant diagrams in the functor
simplicial set. -/
abbrev diagramMappingSpaceToConstant (p : K ⟶ C) (y : C _⦋0⦌) : SSet.{u} :=
  cylinderMappingFiber (SSet.functionSpaceVertexEquiv K C p)
    (SSet.functionSpaceVertexEquiv K C (SSet.const y))

private abbrev cylinderReorder (K T : SSet.{u}) :
    (K ⊗ T) ⊗ (Δ[1] : SSet.{u}) ≅ K ⊗ (Δ[1] ⊗ T) :=
  (α_ K T Δ[1]) ≪≫ (Iso.refl K ⊗ᵢ (β_ T (Δ[1] : SSet.{u})))

private theorem cylinderReorder_endpoint (K T : SSet.{u}) (i : Fin 2) :
    (CartesianMonoidalCategory.lift (𝟙 (K ⊗ T))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))) ≫ (cylinderReorder K T).hom =
      (K ◁ leftCylinderEndpoint i T) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [cylinderReorder]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [cylinderReorder, leftCylinderEndpoint]
    · simp [cylinderReorder, leftCylinderEndpoint]

private theorem const_functionSpaceVertexEquiv_uncurry (p : K ⟶ C) (T : SSet.{u}) :
    uncurry (SSet.const (SSet.functionSpaceVertexEquiv K C p) : T ⟶ (ihom K).obj C) =
      fst K T ≫ p := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀.{u}
  have h : (SSet.const (SSet.functionSpaceVertexEquiv K C p) : (Δ[0] : SSet.{u}) ⟶ _) =
      e.inv ≫ curry' p := by
    rw [← SSet.yonedaEquiv_symm_zero]
    simp [SSet.functionSpaceVertexEquiv, e]
  let t := SSet.stdSimplex.isTerminalObj₀.from T
  have ht : (SSet.const (SSet.functionSpaceVertexEquiv K C p) : T ⟶ _) =
      t ≫ SSet.const (SSet.functionSpaceVertexEquiv K C p) := (SSet.comp_const _ _).symm
  rw [ht, h, uncurry_natural_left, uncurry_natural_left, curry', uncurry_curry,
    ← Category.assoc, ← Category.assoc]
  congr 1

private def fatConeCylinderHomEquiv (p : K ⟶ C) (y : C _⦋0⦌) (T : SSet.{u}) :
    (T ⟶ fatUndercategoryFiber p (SSet.const y)) ≃
      (T ⟶ diagramMappingSpaceToConstant p y) := by
  let x := SSet.functionSpaceVertexEquiv K C p
  let z := SSet.functionSpaceVertexEquiv K C (SSet.const y)
  let e := cylinderReorder K T
  let ft := fatJoinCylinder K T
  have end₀ : (SSet.ι₀ : K ⊗ T ⟶ (K ⊗ T) ⊗ Δ[1]) ≫ e.hom =
      K ◁ leftCylinderEndpoint 0 T := by
    rw [← LeanFormalizations.Quasicategories.ι₀_braiding_eq_leftCylinderEndpoint]
    exact cylinderReorder_endpoint K T 0
  have end₁ : (SSet.ι₁ : K ⊗ T ⟶ (K ⊗ T) ⊗ Δ[1]) ≫ e.hom =
      K ◁ leftCylinderEndpoint 1 T := by
    rw [← LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint]
    exact cylinderReorder_endpoint K T 1
  refine (fatConeFiberHomEquiv p y T).trans (Equiv.trans ?_
    (cylinderMappingFiberHomEquiv x z).symm)
  refine
    { toFun := fun f ↦ ⟨curry (e.inv ≫ ft ≫ f.val), ?_, ?_⟩
      invFun := fun g ↦ ?_
      left_inv := ?_
      right_inv := ?_ }
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, const_functionSpaceVertexEquiv_uncurry,
      ← end₀, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
      ι₀_fatJoinCylinder, Category.assoc, f.property.1]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, const_functionSpaceVertexEquiv_uncurry,
      ← end₁, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
      ι₁_fatJoinCylinder, Category.assoc, f.property.2, SSet.comp_const, SSet.comp_const]
  · let b := (SSet.const y : T ⟶ C)
    have h₀ : SSet.ι₀ ≫ e.hom ≫ uncurry g.val = fst K T ≫ p := by
      rw [← Category.assoc, end₀, ← uncurry_natural_left, g.property.1,
        const_functionSpaceVertexEquiv_uncurry]
    have h₁ : SSet.ι₁ ≫ e.hom ≫ uncurry g.val = snd K T ≫ b := by
      rw [← Category.assoc, end₁, ← uncurry_natural_left, g.property.2,
        const_functionSpaceVertexEquiv_uncurry, SSet.comp_const]
      exact (SSet.comp_const _ _).symm
    let f := fatJoin.desc p (e.hom ≫ uncurry g.val) b h₀ h₁
    exact ⟨f, fatJoin.inl_desc _ _ _ _ _, fatJoin.inr_desc _ _ _ _ _⟩
  · intro f
    apply Subtype.ext
    apply fatJoin.hom_ext
    · rw [fatJoin.inl_desc, f.property.1]
    · rw [fatJoin.cylinder_desc, uncurry_curry, Iso.hom_inv_id_assoc]
    · rw [fatJoin.inr_desc, f.property.2]
  · intro g
    apply Subtype.ext
    change curry (e.inv ≫ fatJoinCylinder K T ≫
      fatJoin.desc p (e.hom ≫ uncurry g.val) (SSet.const y) _ _) = g.val
    rw [fatJoin.cylinder_desc, Iso.inv_hom_id_assoc, curry_uncurry]

private theorem fatConeCylinderHomEquiv_probe (p : K ⟶ C) (y : C _⦋0⦌) (T : SSet.{u})
    (f : T ⟶ fatUndercategoryFiber p (SSet.const y)) :
    (cylinderMappingFiberHomEquiv (SSet.functionSpaceVertexEquiv K C p)
      (SSet.functionSpaceVertexEquiv K C (SSet.const y)) (fatConeCylinderHomEquiv p y T f)).val =
        curry ((cylinderReorder K T).inv ≫ fatJoinCylinder K T ≫ (fatConeFiberHomEquiv p y T f).val) := by
  unfold fatConeCylinderHomEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem cylinderReorder_inv_naturality (K : SSet.{u}) {T U : SSet.{u}} (k : T ⟶ U) :
    (K ◁ ((Δ[1] : SSet.{u}) ◁ k)) ≫ (cylinderReorder K U).inv =
      (cylinderReorder K T).inv ≫ ((K ◁ k) ▷ Δ[1]) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [cylinderReorder]
  · simp [cylinderReorder]

set_option backward.isDefEq.respectTransparency false in
private theorem fatConeCylinderHomEquiv_naturality (p : K ⟶ C) (y : C _⦋0⦌)
    {T U : SSet.{u}} (k : T ⟶ U) (f : U ⟶ fatUndercategoryFiber p (SSet.const y)) :
    fatConeCylinderHomEquiv p y T (k ≫ f) = k ≫ fatConeCylinderHomEquiv p y U f := by
  apply (cylinderMappingFiberHomEquiv (SSet.functionSpaceVertexEquiv K C p)
    (SSet.functionSpaceVertexEquiv K C (SSet.const y))).injective
  apply Subtype.ext
  rw [fatConeCylinderHomEquiv_probe, cylinderMappingFiberHomEquiv_naturality,
    fatConeCylinderHomEquiv_probe, ← curry_natural_left, fatConeFiberHomEquiv_naturality,
    fatJoin.cylinder_map_assoc]
  change curry ((cylinderReorder K T).inv ≫ ((K ◁ k) ▷ Δ[1]) ≫ _) = _
  rw [← Category.assoc, ← cylinderReorder_inv_naturality, Category.assoc]

/-- The fat strict fiber over a point is the actual cylinder mapping space
from the diagram to the constant diagram at that point. -/
def fatUndercategoryFiberIsoMappingSpaceToConstant (p : K ⟶ C) (y : C _⦋0⦌) :
    fatUndercategoryFiber p (SSet.const y) ≅ diagramMappingSpaceToConstant p y := by
  let A := fatUndercategoryFiber p (SSet.const y)
  let B := diagramMappingSpaceToConstant p y
  let e := fatConeCylinderHomEquiv p y A
  let e' := fatConeCylinderHomEquiv p y B
  let f := e (𝟙 _)
  let g := e'.symm (𝟙 _)
  have hg : e' g = 𝟙 _ := e'.apply_symm_apply _
  refine ⟨f, g, ?_, ?_⟩
  · apply e.injective
    exact (fatConeCylinderHomEquiv_naturality p y f g).trans (by rw [hg, Category.comp_id])
  · exact (fatConeCylinderHomEquiv_naturality p y g (𝟙 _)).symm.trans (by rw [Category.comp_id]; exact hg)

private theorem homotopyInverse_postcomp_iff {A B D : SSet.{u}} [A.KanComplex] [B.KanComplex]
    [D.KanComplex] (f : A ⟶ B) (g : B ⟶ D) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) ↔ HasSimplicialHomotopyInverse f := by
  let A' : KanHomotopyCategory := ⟨A, inferInstance⟩
  let B' : KanHomotopyCategory := ⟨B, inferInstance⟩
  let D' : KanHomotopyCategory := ⟨D, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := B') (Y := D') g) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := B') (Y := D') g).2 hg
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A') (Y := D'),
    ← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A') (Y := B'),
    KanHomotopyCategory.classOf_comp (X := A') (Y := B') (Z := D') f g]
  exact isIso_comp_right_iff _ _

/-- The actual apex restriction of the chosen cone is the map of its apex vertex. -/
theorem colimitConeApex_const (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    (SSet.const (colimitConeApex q) : (Δ[0] : SSet.{u}) ⟶ C) =
      simplicialJoinInr K Δ[0] ≫ q := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- The strict fiber over the target at the apex is the left mapping space. -/
def colimitConeApexFiberIso (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌) :
    simplicialUndercategoryFiber (simplicialJoinInr K Δ[0] ≫ q) (SSet.const y) ≅
      LeanFormalizations.Quasicategories.leftMappingSpace (colimitConeApex q) y :=
  eqToIso (congrArg (fun v ↦ simplicialUndercategoryFiber v (SSet.const y))
    (colimitConeApex_const q).symm) ≪≫ simplicialUndercategoryPointFiberIsoLeftMappingSpace _ _

/-- The comparison from maps out of the specified apex to maps from its
diagram into the constant diagram at the target vertex. -/
def colimitMappingSpaceComposition [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.leftMappingSpace (colimitConeApex q) y ⟶
      diagramMappingSpaceToConstant (colimitConeDiagram q) y :=
  (colimitConeApexFiberIso q y).inv ≫ colimitConeFiberComposition q y ≫
    fatUndercategoryFiberComparison (colimitConeDiagram q) (SSet.const y) ≫
      (fatUndercategoryFiberIsoMappingSpaceToConstant (colimitConeDiagram q) y).hom

set_option backward.isDefEq.respectTransparency false in
/-- The specified cone is colimiting if and only if the comparison out of its
apex is a homotopy equivalence for every target vertex. -/
theorem isColimitDiagram_iff_hasSimplicialHomotopyInverse_colimitMappingSpaceComposition
    [C.Quasicategory] (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram q ↔ ∀ y : C _⦋0⦌,
      HasSimplicialHomotopyInverse (colimitMappingSpaceComposition q y) := by
  rw [isColimitDiagram_iff_hasSimplicialHomotopyInverse_coneFiberComposition]
  apply forall_congr'
  intro y
  let p := colimitConeDiagram q
  let w := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let : (simplicialUndercategoryFiber p w).KanComplex := kanComplex_simplicialUndercategoryFiber p w
  let : (simplicialUndercategoryFiber (simplicialJoinInr K Δ[0] ≫ q) w).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ w
  let : (LeanFormalizations.Quasicategories.leftMappingSpace (colimitConeApex q) y).KanComplex :=
    LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex _ _
  let : (fatUndercategoryFiber p w).KanComplex := kanComplex_fatUndercategoryFiber p w
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : (diagramMappingSpaceToConstant p y).KanComplex :=
    LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex _ _
  have ha := hasSimplicialHomotopyInverse_of_rlp_monomorphisms (colimitConeApexFiberIso q y).inv
    (MorphismProperty.of_isIso _ _)
  have hb := hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison p w
  have hc := hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    (fatUndercategoryFiberIsoMappingSpaceToConstant p y).hom (MorphismProperty.of_isIso _ _)
  simp only [colimitMappingSpaceComposition, ← Category.assoc]
  exact ((homotopyInverse_postcomp_iff _ _ hc).trans
    ((homotopyInverse_postcomp_iff _ _ hb).trans (homotopyInverse_comp_iff _ _ ha))).symm

private abbrev fatProductCylinder (K A T : SSet.{u}) :
    K ⊗ ((A ⊗ T) ⊗ (Δ[1] : SSet.{u})) ⟶ ((K ⊗ A) ⊗ T) ⊗ Δ[1] :=
  (α_ K (A ⊗ T) Δ[1]).inv ≫ ((α_ K A T).inv ▷ Δ[1])

private theorem fatProductCylinder_end (K A T : SSet.{u}) (i : Fin 2) :
    (K ◁ CartesianMonoidalCategory.lift (𝟙 (A ⊗ T))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))) ≫ fatProductCylinder K A T =
      (α_ K A T).inv ≫ CartesianMonoidalCategory.lift (𝟙 ((K ⊗ A) ⊗ T))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [fatProductCylinder]
    · simp [fatProductCylinder]
  · simp [fatProductCylinder]

/-- Product on the left of a two-block fat join acts on the left block and
is forgotten on the right block. -/
private def fatJoinProduct (K A T : SSet.{u}) :
    K ⊗ fatJoin A T ⟶ fatJoin (K ⊗ A) T :=
  uncurry (fatJoin.desc (curry (fatJoinInl (K ⊗ A) T))
    (curry (fatProductCylinder K A T ≫ fatJoinCylinder (K ⊗ A) T))
    (curry (snd K T ≫ fatJoinInr (K ⊗ A) T)) (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
        ← Category.assoc]
      have h := fatProductCylinder_end K A T 0
      change (K ◁ SSet.ι₀) ≫ fatProductCylinder K A T = (α_ K A T).inv ≫ SSet.ι₀ at h
      rw [h, Category.assoc, ι₀_fatJoinCylinder]
      rfl) (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
        ← Category.assoc]
      have h := fatProductCylinder_end K A T 1
      change (K ◁ SSet.ι₁) ≫ fatProductCylinder K A T = (α_ K A T).inv ≫ SSet.ι₁ at h
      rw [h, Category.assoc, ι₁_fatJoinCylinder]
      simp))

@[reassoc]
private theorem fatJoinProduct_inl (K A T : SSet.{u}) :
    (K ◁ fatJoinInl A T) ≫ fatJoinProduct K A T = fatJoinInl (K ⊗ A) T := by
  rw [fatJoinProduct, ← uncurry_natural_left, fatJoin.inl_desc, uncurry_curry]

@[reassoc]
private theorem fatJoinProduct_cylinder (K A T : SSet.{u}) :
    (K ◁ fatJoinCylinder A T) ≫ fatJoinProduct K A T =
      fatProductCylinder K A T ≫ fatJoinCylinder (K ⊗ A) T := by
  rw [fatJoinProduct, ← uncurry_natural_left, fatJoin.cylinder_desc, uncurry_curry]

@[reassoc]
private theorem fatJoinProduct_inr (K A T : SSet.{u}) :
    (K ◁ fatJoinInr A T) ≫ fatJoinProduct K A T = snd K T ≫ fatJoinInr (K ⊗ A) T := by
  rw [fatJoinProduct, ← uncurry_natural_left, fatJoin.inr_desc, uncurry_curry]

private abbrev thinConeProbe (p : K ⟶ C) (y : C _⦋0⦌) {T : SSet.{u}}
    (f : T ⟶ simplicialUndercategoryFiber p (SSet.const y)) :
    simplicialJoin K T ⟶ C :=
  (simplicialUndercategoryHomEquiv p T (f ≫ pullback.fst _ _)).val

private theorem thinConeProbe_inr (p : K ⟶ C) (y : C _⦋0⦌) {T : SSet.{u}}
    (f : T ⟶ simplicialUndercategoryFiber p (SSet.const y)) :
    simplicialJoinInr K T ≫ thinConeProbe p y f = SSet.const y := by
  rw [thinConeProbe, ← simplicialUndercategoryProjection_homEquiv, Category.assoc,
    pullback.condition, ← Category.assoc, SSet.comp_const]

private theorem thinConeProbe_restrict {L : SSet.{u}} (p : K ⟶ C) (i : L ⟶ K) (y : C _⦋0⦌)
    {T : SSet.{u}} (f : T ⟶ simplicialUndercategoryFiber p (SSet.const y)) :
    thinConeProbe (i ≫ p) y (f ≫ simplicialUndercategoryFiberRestrict p i (SSet.const y)) =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 T) ≫ thinConeProbe p y f := by
  rw [thinConeProbe, Category.assoc, simplicialUndercategoryFiberRestrict,
    simplicialUndercategoryFiberChange_fst, ← Category.assoc,
    simplicialUndercategoryHomEquiv_change, Category.comp_id]

private theorem thinConeProbe_cylinderComparison (p : K ⟶ C) (y : C _⦋0⦌)
    {T : SSet.{u}} (f : T ⟶ simplicialUndercategoryFiber p (SSet.const y)) :
    (cylinderMappingFiberHomEquiv (SSet.functionSpaceVertexEquiv K C p)
      (SSet.functionSpaceVertexEquiv K C (SSet.const y)) (f ≫
        fatUndercategoryFiberComparison p (SSet.const y) ≫
          (fatUndercategoryFiberIsoMappingSpaceToConstant p y).hom)).val =
      curry ((cylinderReorder K T).inv ≫ fatJoinCylinderComparison K T ≫ thinConeProbe p y f) := by
  rw [← Category.assoc]
  change (cylinderMappingFiberHomEquiv _ _
    ((f ≫ fatUndercategoryFiberComparison p (SSet.const y)) ≫
      fatConeCylinderHomEquiv p y _ (𝟙 _))).val = _
  rw [← fatConeCylinderHomEquiv_naturality, Category.comp_id, fatConeCylinderHomEquiv_probe]
  congr 1
  change _ ≫ fatJoinCylinder K T ≫
    (fatUndercategoryHomEquiv p T ((f ≫ fatUndercategoryFiberComparison p (SSet.const y)) ≫
      pullback.fst _ _)).val = _
  rw [Category.assoc f, fatUndercategoryFiberComparison_fst, ← Category.assoc f,
    fatUndercategoryHomEquiv_comparison, ← Category.assoc (fatJoinCylinder K T), fatJoinCylinder_comparison]

private abbrev endpointVertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm i

private abbrev pointInProduct (K : SSet.{u}) (i : Fin 2) : K ⟶ K ⊗ (Δ[1] : SSet.{u}) :=
  lift (𝟙 K) (SSet.const (endpointVertex i))

private def coneEdgeShape (K : SSet.{u}) : K ⊗ (Δ[1] : SSet.{u}) ⟶ simplicialJoin K Δ[0] :=
  lift (lift (fst K Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd K Δ[1]) ≫
    fatJoinCylinderComparison K (Δ[0] : SSet.{u})

@[reassoc]
private theorem pointInProduct_zero_coneEdgeShape (K : SSet.{u}) :
    pointInProduct K 0 ≫ coneEdgeShape K = simplicialJoinInl K Δ[0] := by
  let a := lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K)
  have h : pointInProduct K 0 ≫ lift
      (lift (fst K Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd K Δ[1]) =
        a ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [a, SSet.ι₀]
    · simp [a, SSet.ι₀]
  rw [coneEdgeShape, ← Category.assoc, h, Category.assoc, ι₀_fatJoinCylinderComparison,
    ← Category.assoc]
  simp [a]

@[reassoc]
private theorem pointInProduct_one_coneEdgeShape (K : SSet.{u}) :
    pointInProduct K 1 ≫ coneEdgeShape K =
      SSet.stdSimplex.isTerminalObj₀.from K ≫ simplicialJoinInr K Δ[0] := by
  let a := lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K)
  have h : pointInProduct K 1 ≫ lift
      (lift (fst K Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd K Δ[1]) =
        a ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [a, SSet.ι₁]
    · simp [a, SSet.ι₁]
  rw [coneEdgeShape, ← Category.assoc, h, Category.assoc, ι₁_fatJoinCylinderComparison,
    ← Category.assoc]
  simp [a]

/-- The natural transformation from the diagram of the cone to the constant
diagram at its apex. It is the cylinder of the specified join cone. -/
def colimitConeNaturalTransformation (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C :=
  curry (coneEdgeShape K ≫ q)

/-- The endpoints of the transformation are the specified diagram and
the constant diagram at the actual cone point. -/
theorem colimitConeNaturalTransformation_endpoints (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ colimitConeNaturalTransformation q =
        (SSet.const (SSet.functionSpaceVertexEquiv K C (colimitConeDiagram q)) :
          (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C) ∧
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ colimitConeNaturalTransformation q =
        (SSet.const (SSet.functionSpaceVertexEquiv K C (SSet.const (colimitConeApex q))) :
          (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C) := by
  have h (i : Fin 2) :
      (K ◁ (SSet.const (endpointVertex i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) =
        fst K Δ[0] ≫ pointInProduct K i := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  constructor
  · apply uncurry_injective
    rw [colimitConeNaturalTransformation, uncurry_natural_left, uncurry_curry,
      const_functionSpaceVertexEquiv_uncurry, h, Category.assoc,
      pointInProduct_zero_coneEdgeShape_assoc]
  · apply uncurry_injective
    rw [colimitConeNaturalTransformation, uncurry_natural_left, uncurry_curry,
      const_functionSpaceVertexEquiv_uncurry, h, Category.assoc,
      pointInProduct_one_coneEdgeShape_assoc, ← colimitConeApex_const, SSet.comp_const, SSet.comp_const]
/-- The cylinder of families under an edge, obtained by restricting the
fat join to the specified vertex of the edge. -/
def fatEdgeCylinder (i : Fin 2) (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ T ⟶ fatJoin Δ[1] T :=
  lift (lift (SSet.const (endpointVertex i)) (snd Δ[1] T)) (fst Δ[1] T) ≫ fatJoinCylinder Δ[1] T

@[reassoc]
private theorem fatEdgeCylinder_product (K : SSet.{u}) (i : Fin 2) (T : SSet.{u}) :
    (K ◁ fatEdgeCylinder i T) ≫ fatJoinProduct K Δ[1] T =
      (cylinderReorder K T).inv ≫
        ((pointInProduct K i ⊗ₘ 𝟙 T) ▷ Δ[1]) ≫ fatJoinCylinder (K ⊗ Δ[1]) T := by
  let l := lift (lift (SSet.const (endpointVertex i)) (snd Δ[1] T)) (fst Δ[1] T)
  have h : (K ◁ l) ≫ fatProductCylinder K Δ[1] T =
      (cylinderReorder K T).inv ≫ ((pointInProduct K i ⊗ₘ 𝟙 T) ▷ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [l, fatProductCylinder, cylinderReorder]
      · simp [l, fatProductCylinder, cylinderReorder]
    · simp [l, fatProductCylinder, cylinderReorder]
  rw [fatEdgeCylinder, whiskerLeft_comp, Category.assoc, fatJoinProduct_cylinder, ← Category.assoc,
    h, Category.assoc]

private def coneCompositionFamily (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌)
    {T : SSet.{u}} (f : T ⟶ simplicialUndercategoryFiber q (SSet.const y)) :
    fatJoin Δ[1] T ⟶ (ihom K).obj C :=
  curry (fatJoinProduct K Δ[1] T ≫ fatJoin.map (coneEdgeShape K) (𝟙 T) ≫
    fatJoinComparison (simplicialJoin K Δ[0]) T ≫ thinConeProbe q y f)

private theorem coneCompositionFamily_inl (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌)
    {T : SSet.{u}} (f : T ⟶ simplicialUndercategoryFiber q (SSet.const y)) :
    fatJoinInl Δ[1] T ≫ coneCompositionFamily q y f = colimitConeNaturalTransformation q := by
  rw [coneCompositionFamily, colimitConeNaturalTransformation, ← curry_natural_left,
    fatJoinProduct_inl_assoc, fatJoin.inl_map_assoc, fatJoinInl_comparison_assoc]
  congr 1
  rw [thinConeProbe, (simplicialUndercategoryHomEquiv q T (f ≫ pullback.fst _ _)).property]

private theorem coneCompositionFamily_inr (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌)
    {T : SSet.{u}} (f : T ⟶ simplicialUndercategoryFiber q (SSet.const y)) :
    fatJoinInr Δ[1] T ≫ coneCompositionFamily q y f =
      SSet.const (SSet.functionSpaceVertexEquiv K C (SSet.const y)) := by
  rw [coneCompositionFamily, ← curry_natural_left, fatJoinProduct_inr_assoc, fatJoin.inr_map_assoc,
    Category.id_comp, fatJoinInr_comparison_assoc, thinConeProbe_inr, SSet.comp_const]
  apply uncurry_injective
  rw [uncurry_curry, const_functionSpaceVertexEquiv_uncurry, SSet.comp_const]

private theorem coneCompositionFamily_cylinder (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (y : C _⦋0⦌) {T : SSet.{u}} (f : T ⟶ simplicialUndercategoryFiber q (SSet.const y)) (i : Fin 2) :
    fatEdgeCylinder i T ≫ coneCompositionFamily q y f =
      curry ((cylinderReorder K T).inv ≫
        (((pointInProduct K i ≫ coneEdgeShape K) ⊗ₘ 𝟙 T) ▷ Δ[1]) ≫
          fatJoinCylinderComparison (simplicialJoin K Δ[0]) T ≫ thinConeProbe q y f) := by
  rw [coneCompositionFamily, ← curry_natural_left, fatEdgeCylinder_product_assoc,
    fatJoin.cylinder_map_assoc, fatJoinCylinder_comparison_assoc]
  simp only [← Category.assoc, ← comp_whiskerRight, tensorHom_comp_tensorHom, Category.id_comp]

private theorem coneCompositionFamily_zero (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (y : C _⦋0⦌) {T : SSet.{u}} (f : T ⟶ simplicialUndercategoryFiber q (SSet.const y)) :
    fatEdgeCylinder 0 T ≫ coneCompositionFamily q y f =
      (cylinderMappingFiberHomEquiv (SSet.functionSpaceVertexEquiv K C (colimitConeDiagram q))
        (SSet.functionSpaceVertexEquiv K C (SSet.const y)) (f ≫
          simplicialUndercategoryFiberRestrict q (simplicialJoinInl K Δ[0]) (SSet.const y) ≫
          fatUndercategoryFiberComparison (colimitConeDiagram q) (SSet.const y) ≫
          (fatUndercategoryFiberIsoMappingSpaceToConstant (colimitConeDiagram q) y).hom)).val := by
  rw [coneCompositionFamily_cylinder, pointInProduct_zero_coneEdgeShape, ← Category.assoc f,
    thinConeProbe_cylinderComparison, thinConeProbe_restrict, fatJoinCylinderComparison_naturality_assoc]

private abbrev apexProbeCylinder (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ T ⟶ ((Δ[0] : SSet.{u}) ⊗ T) ⊗ Δ[1] :=
  lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (snd Δ[1] T)) (fst Δ[1] T)

/-- A probe of the left mapping space out of the apex, viewed as an actual
fixed-endpoint cylinder in the ambient simplicial set. -/
def colimitConeApexMappingCylinder (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌)
    {T : SSet.{u}} (f : T ⟶ LeanFormalizations.Quasicategories.leftMappingSpace (colimitConeApex q) y) :
    (Δ[1] : SSet.{u}) ⊗ T ⟶ C :=
  apexProbeCylinder T ≫ fatJoinCylinderComparison (Δ[0] : SSet.{u}) T ≫
    thinConeProbe (simplicialJoinInr K Δ[0] ≫ q) y (f ≫ (colimitConeApexFiberIso q y).inv)

set_option backward.isDefEq.respectTransparency false in
private theorem coneCompositionFamily_one (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (y : C _⦋0⦌) {T : SSet.{u}} (f : T ⟶ simplicialUndercategoryFiber q (SSet.const y)) :
    fatEdgeCylinder 1 T ≫ coneCompositionFamily q y f =
      curry (snd K (Δ[1] ⊗ T) ≫ apexProbeCylinder T ≫ fatJoinCylinderComparison Δ[0] T ≫
        thinConeProbe (simplicialJoinInr K Δ[0] ≫ q) y
          (f ≫ simplicialUndercategoryFiberRestrict q (simplicialJoinInr K Δ[0]) (SSet.const y))) := by
  let t := SSet.stdSimplex.isTerminalObj₀.from K
  have h : (cylinderReorder K T).inv ≫ ((t ⊗ₘ 𝟙 T) ▷ Δ[1]) =
      snd K (Δ[1] ⊗ T) ≫ apexProbeCylinder T := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [cylinderReorder, apexProbeCylinder]
    · simp [cylinderReorder, apexProbeCylinder]
  have hmap : ((t ≫ simplicialJoinInr K Δ[0]) ⊗ₘ 𝟙 T) ▷ (Δ[1] : SSet.{u}) =
      ((t ⊗ₘ 𝟙 T) ▷ Δ[1]) ≫ ((simplicialJoinInr K Δ[0] ⊗ₘ 𝟙 T) ▷ Δ[1]) := by
    rw [← comp_whiskerRight, tensorHom_comp_tensorHom, Category.id_comp]
  rw [coneCompositionFamily_cylinder, pointInProduct_one_coneEdgeShape, hmap, thinConeProbe_restrict]
  simp only [Category.assoc]
  rw [fatJoinCylinderComparison_naturality_assoc (simplicialJoinInr K Δ[0]) (𝟙 T),
    ← Category.assoc (cylinderReorder K T).inv, h, Category.assoc]

/-- The two cylinders in the functor simplicial set come from a single
extension of the natural-transformation edge. Its second leg is the constant
diagram on the given family of maps out of the apex. Its long leg is the
image by the mapping-space comparison. This gives the coherent precomposition
specified in HTT Lemma 4.2.4.3. -/
theorem exists_colimitMappingSpaceCompositionWitness [C.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌) {T : SSet.{u}}
    (f : T ⟶ LeanFormalizations.Quasicategories.leftMappingSpace (colimitConeApex q) y) :
    ∃ w : fatJoin (Δ[1] : SSet.{u}) T ⟶ (ihom K).obj C,
      fatJoinInl Δ[1] T ≫ w = colimitConeNaturalTransformation q ∧
      fatJoinInr Δ[1] T ≫ w = SSet.const (SSet.functionSpaceVertexEquiv K C (SSet.const y)) ∧
      fatEdgeCylinder 1 T ≫ w =
        curry (snd K (Δ[1] ⊗ T) ≫ colimitConeApexMappingCylinder q y f) ∧
      fatEdgeCylinder 0 T ≫ w =
        (cylinderMappingFiberHomEquiv (SSet.functionSpaceVertexEquiv K C (colimitConeDiagram q))
          (SSet.functionSpaceVertexEquiv K C (SSet.const y)) (f ≫ colimitMappingSpaceComposition q y)).val := by
  let b := f ≫ (colimitConeApexFiberIso q y).inv
  let a := b ≫ colimitConeApexFiberSection q y
  refine ⟨coneCompositionFamily q y a, coneCompositionFamily_inl q y a,
    coneCompositionFamily_inr q y a, ?_, ?_⟩
  · rw [coneCompositionFamily_one, colimitConeApexMappingCylinder]
    have h : a ≫ simplicialUndercategoryFiberRestrict q (simplicialJoinInr K Δ[0]) (SSet.const y) = b := by
      unfold a
      rw [Category.assoc, colimitConeApexFiberSection_restriction, Category.comp_id]
    rw [h]
  · rw [coneCompositionFamily_zero, colimitMappingSpaceComposition, colimitConeFiberComposition]
    unfold a b
    simp only [Category.assoc]

end MappingToConstant

end

end HigherToposTheory
