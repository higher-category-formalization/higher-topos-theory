module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
public import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.CoproductsInOppositeCatInfinity
import HigherToposTheory.Chapter6.EtaleProductProjections
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.LTopSlicesPreserveColimits
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SlicewiseEquivalences
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.UniversalColimitsClassifier
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Étale morphisms out of a coproduct of ∞-topoi

Let `Y` be an ∞-topos.

- `exists_sliceEquivalence_pi_of_isCoproductDiagram`: if `V` is the coproduct of a small family of
  objects `Uᵢ` of `Y`, then `Y_{/V}` is equivalent to `∏ Y_{/Uᵢ}`, compatibly with the functors from
  `Y` which are right adjoint to the projections. This follows from
  [HTT Proposition 6.3.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=641):
  the functor `V ↦ Y_{/V}` to `LTopᵒᵖ` and the inclusion of `LTopᵒᵖ` in `Cat∞ᵒᵖ` preserve
  coproducts, and a coproduct in `Cat∞ᵒᵖ` is a product of ∞-categories.
- `isEtaleInverseImage_pi_iff`: a functor `g : Y ⟶ ∏ Xᵢ` to a small product of ∞-topoi is an étale
  inverse image functor if and only if all its components are. If the component at `i` is étale over
  `Uᵢ`, then `g` is étale over the coproduct of the `Uᵢ`.

The second statement is used in step (a) of the proof of
[HTT Theorem 6.3.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=641).
The full faithfulness of `U ↦ Y_{/U}` in Remark 6.3.5.10 is not needed.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- The slices of `Y` over the objects `Uᵢ` and `V` have the *descent property of a coproduct*. -/
private def SliceProduct {Y : SSet.{v}} {ι : Type v} (U : ι → Y _⦋0⦌) (V : Y _⦋0⦌) : Prop :=
  ∃ (r : Y ⟶ simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{v}) ⟶ Y))
    (s : ∀ i, Y ⟶ simplicialOvercategory (SSet.const (U i) : (Δ[0] : SSet.{v}) ⟶ Y))
    (c : simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{v}) ⟶ Y) ⟶
      ∏ᶜ fun i ↦ simplicialOvercategory (SSet.const (U i) : (Δ[0] : SSet.{v}) ⟶ Y)),
    IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection (SSet.const V)) r ∧
      (∀ i, IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection (SSet.const (U i)))
        (s i)) ∧
        categoricalEquivalences c ∧ ∀ i, AreHomotopic (r ≫ c ≫ Pi.π _ i) (s i)

private theorem exists_homotopyInverse'' {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {e : A ⟶ B} (he : categoricalEquivalences e) :
    ∃ e' : B ⟶ A, AreHomotopic (e ≫ e') (𝟙 A) ∧ AreHomotopic (e' ≫ e) (𝟙 B) := by
  obtain ⟨e', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨e', (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

private theorem categoricalEquivalences_of_inverse {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] {f : A ⟶ B} {g : B ⟶ A} (h : AreHomotopic (f ≫ g) (𝟙 A))
    (h' : AreHomotopic (g ≫ f) (𝟙 B)) : categoricalEquivalences f :=
  (categoricalEquivalences_iff_exists_inverse f).2
    ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h'⟩

/-- A product of equivalences of ∞-categories is one, with a homotopy inverse. -/
private theorem exists_inverse_piMap {ι : Type u} {A B : ι → SSet.{u}}
    (hA : ∀ i, (A i).Quasicategory) (hB : ∀ i, (B i).Quasicategory) {e : ∀ i, A i ⟶ B i}
    (he : ∀ i, categoricalEquivalences (e i)) :
    ∃ e' : ∀ i, B i ⟶ A i, categoricalEquivalences (Limits.Pi.map e) ∧
      categoricalEquivalences (Limits.Pi.map e') ∧ ∀ i, AreHomotopic (e i ≫ e' i) (𝟙 _) := by
  have := quasicategory_pi_of_factors hA
  have := quasicategory_pi_of_factors hB
  choose e' h₁ h₂ using fun i ↦ exists_homotopyInverse'' (he i)
  have h₁' : AreHomotopic (Limits.Pi.map e ≫ Limits.Pi.map e') (𝟙 _) :=
    (areHomotopic_pi_iff hA).2 fun i ↦ by
      simpa using (h₁ i).comp_left (Pi.π A i)
  have h₂' : AreHomotopic (Limits.Pi.map e' ≫ Limits.Pi.map e) (𝟙 _) :=
    (areHomotopic_pi_iff hB).2 fun i ↦ by
      simpa using (h₂ i).comp_left (Pi.π B i)
  exact ⟨e', categoricalEquivalences_of_inverse h₁' h₂', categoricalEquivalences_of_inverse h₂' h₁',
    h₁⟩

private theorem small_nerve_discrete {A : Type v} [Small.{u} A] :
    FunctorToTypes.Small.{u} (nerve (Discrete A)) := fun _ ↦
  small_of_injective (β := A) (f := fun c ↦ (c.obj 0).as) fun c c' h ↦
    CategoryTheory.Functor.ext (fun i ↦ by
      have h₁ := Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le i)))
      have h₂ := Discrete.eq_of_hom (c'.map (homOfLE (Fin.zero_le i)))
      exact Discrete.ext (h₁.symm.trans (h.trans h₂))) fun _ _ _ ↦ Subsingleton.elim _ _

private theorem quasicategory_of_iso' {X Y : SSet.{u}} (e : X ≅ Y) [Y.Quasicategory] :
    X.Quasicategory := by
  have : InnerFibration e.hom :=
    (innerFibration_iff e.hom).2 (MorphismProperty.rlp_of_isIso _ e.hom)
  exact SSet.quasicategory_of_innerFibration e.hom

/-- The slice functor of an ∞-topos carries coproduct diagrams to coproduct diagrams of
`Cat∞ᵒᵖ`. -/
private theorem isCoproductDiagram_sliceFunctor {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) {A : Type (u + 2)} [Small.{u} A]
    {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 2}) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj Y} (hq : IsCoproductDiagram q)
    {F : (SSet.uliftFunctor.{u + 2, u + 1}).obj Y ⟶ catInfinity.{u + 1}.op}
    (hF : ClassifiesCartesianFibration (arrowEndpoint Y 1)
      (F ≫ catInfinity.oppositeIso.{u + 1}.hom)) : IsCoproductDiagram (q ≫ F) := by
  have := hY.quasicategory_ambient
  have h : PresheafAmbient.PreservesSmallColimits.{u, u + 2}
      (F ≫ catInfinity.oppositeIso.{u + 1}.hom) :=
    hF.preservesSmallColimits_of_descent.{u, u + 1} hY.admitsSmallColimits
      fun _ _ _ h₁ h₂ ↦ hY.isColimitDiagram_iff_isCartesianTransformation h₁ h₂
  have : FunctorToTypes.Small.{u} (nerve (Discrete A)) := small_nerve_discrete
  have : (catInfinity.{u + 1}.op : SSet.{u + 2}).Quasicategory := quasicategory_op
  have : ambientOppositeCatInfinity.{u + 1}.Quasicategory :=
    quasicategory_of_iso' catInfinity.oppositeIso.{u + 1}.symm
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso catInfinity.oppositeIso.{u + 1}.hom) (q ≫ F)).1 (h q hq)

/-- The legs of the image of a cone. -/
private theorem colimitConeLeg_comp {K C D : SSet.{u}}
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (F : C ⟶ D) (k : K _⦋0⦌) :
    colimitConeLeg (q ≫ F) k = (colimitConeLeg q k).map F := by
  apply Edge.ext
  change (colimitConeLeg (q ≫ F) k).edge = F.app (op ⦋1⦌) (colimitConeLeg q k).edge
  rw [colimitConeLeg_edge, colimitConeLeg_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
    Category.assoc]

private theorem lift_opEdgeFunctor_leg_comp {A : Type (u + 1)} {C : SSet.{u + 1}}
    {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶ C}
    {F : C ⟶ catInfinity.{u}.op} (hq : IsCoproductDiagram (q ≫ F)) {ι : Type u} (σ : ι ≃ A) :
    categoricalEquivalences (Pi.lift fun i ↦
      opEdgeFunctor ((colimitConeLeg q (discreteVertex (σ i))).map F)) := by
  have h : (fun i ↦ opEdgeFunctor ((colimitConeLeg q (discreteVertex (σ i))).map F)) =
      fun i ↦ opEdgeFunctor (colimitConeLeg (q ≫ F) (discreteVertex (σ i))) :=
    funext fun i ↦ congrArg opEdgeFunctor (colimitConeLeg_comp q F _).symm
  rw [h]
  exact categoricalEquivalences_lift_opEdgeFunctor_leg hq σ

/-- The homotopies of the descent theorem, for arbitrary functors. -/
private theorem areHomotopic_lift_comp_map {ι : Type u} {Y S E : SSet.{u}} {B T : ι → SSet.{u}}
    {r : Y ⟶ S} {w : S ⟶ E} {φ : ∀ i, E ⟶ T i} {s : ∀ i, Y ⟶ B i} {z : ∀ i, B i ⟶ T i}
    {z' : ∀ i, T i ⟶ B i} {a : Y ⟶ E} {b : ∀ i, Y ⟶ T i} (h₁ : AreHomotopic a (r ≫ w))
    (h₂ : ∀ i, AreHomotopic (b i) (s i ≫ z i)) (h₃ : ∀ i, AreHomotopic (b i) (a ≫ φ i))
    (hz : ∀ i, AreHomotopic (z i ≫ z' i) (𝟙 _)) (i : ι) :
    AreHomotopic (r ≫ (w ≫ Pi.lift φ ≫ Limits.Pi.map z') ≫ Pi.π B i) (s i) := by
  have h := (((h₁.symm.comp_right (φ i)).trans ((h₃ i).symm.trans (h₂ i))).comp_right (z' i))
  have h' := (hz i).comp_left (s i)
  rw [← Category.assoc] at h'
  simpa using h.trans h'

/-- Descent for a coproduct diagram in the lift of `Y` to the larger universe. -/
private theorem sliceProduct_of_isCoproductDiagram_ulift {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) {A : Type (u + 2)} [Small.{u} A]
    {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 2}) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj Y}
    (hq : IsCoproductDiagram q) {ι : Type (u + 1)} (σ : ι ≃ A) :
    SliceProduct (fun i ↦ ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex (σ i))).down)
      (colimitConeApex q).down := by
  have := hY.quasicategory_ambient
  obtain ⟨G, hG⟩ := hY.exists_isSliceFunctor
  let P := simplicialOvercategoryProjection
    (SSet.const (toposVertex hY) : (Δ[0] : SSet.{u + 2}) ⟶ LTop.{u}.op)
  let F := (G ≫ P) ≫ LTop.{u}.op.ι
  have hF : IsCoproductDiagram (q ≫ F) := isCoproductDiagram_sliceFunctor hY hq hG.classifies
  have hc := lift_opEdgeFunctor_leg_comp hF σ
  let U (i : ι) : Y _⦋0⦌ := ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex (σ i))).down
  let V : Y _⦋0⦌ := (colimitConeApex q).down
  let l (i : ι) : Edge (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj Y) (ULift.up (U i))
    (ULift.up V) := colimitConeLeg q (discreteVertex (σ i))
  let φ (i : ι) : opObject (F.app (op ⦋0⦌) (ULift.up V)) ⟶
      opObject (F.app (op ⦋0⦌) (ULift.up (U i))) := opEdgeFunctor ((l i).map F)
  have hφ : categoricalEquivalences (Pi.lift φ) := hc
  obtain ⟨r, w, hr, hw, hrw⟩ := hG.exists_equivalence V
  choose s z hs hz hsz using fun i ↦ hG.exists_equivalence (U i)
  obtain ⟨z', -, hz', hzz⟩ := exists_inverse_piMap
    (fun i ↦ quasicategory_simplicialOvercategory
      (SSet.const (U i) : (Δ[0] : SSet.{u + 1}) ⟶ Y))
    (fun i ↦ (catInfinity.vertexEquiv _).2) hz
  have tri (i : ι) : AreHomotopic (LTopOpFunctor (overStructureEdge
      (G.app (op ⦋0⦌) (ULift.up (U i))))) (LTopOpFunctor (overStructureEdge
        (G.app (op ⦋0⦌) (ULift.up V))) ≫ φ i) := by
    have h := congrArg (mapHomotopyCategory LTop.{u}.op.ι).map
      (overEdge_comp_homMk (toposVertex hY) ((l i).map G))
    exact (homMk_comp_eq_iff_areHomotopic_opEdgeFunctor _ _ _).1
      (((mapHomotopyCategory LTop.{u}.op.ι).map_comp _ _).symm.trans h)
  refine ⟨r, s, w ≫ Pi.lift φ ≫ Limits.Pi.map z', hr, hs, categoricalEquivalences.comp_mem _ _ hw
    (categoricalEquivalences.comp_mem _ _ hφ hz'), areHomotopic_lift_comp_map hrw hsz (fun i ↦ ?_)
      hzz⟩
  exact ((tri i).comp_left (eqToHom (LTopOpObject_toposVertex hY).symm)).trans
    (Eq.subst (motive := AreHomotopic _) (Category.assoc _ _ _).symm (.refl _))

/-- **Descent for coproducts.** Let `V` be the coproduct of a small family of objects `Uᵢ` of an
∞-topos `Y`. There is an equivalence `Y_{/V} ⟶ ∏ Y_{/Uᵢ}` whose component at `i` is compatible with
the right adjoints `Y ⟶ Y_{/V}` and `Y ⟶ Y_{/Uᵢ}` of the projections. -/
theorem exists_sliceEquivalence_pi_of_isCoproductDiagram {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) {ι : Type (u + 1)} [Small.{u} ι]
    {q : simplicialJoin (nerve (Discrete ι)) (Δ[0] : SSet.{u + 1}) ⟶ Y}
    (hq : IsCoproductDiagram q) {U : ι → Y _⦋0⦌} (hU : colimitConeDiagram q = discreteDiagram U) :
    ∃ (r : Y ⟶ simplicialOvercategory
        (SSet.const (colimitConeApex q) : (Δ[0] : SSet.{u + 1}) ⟶ Y))
      (s : ∀ i, Y ⟶ simplicialOvercategory (SSet.const (U i) : (Δ[0] : SSet.{u + 1}) ⟶ Y))
      (c : simplicialOvercategory (SSet.const (colimitConeApex q) : (Δ[0] : SSet.{u + 1}) ⟶ Y) ⟶
        ∏ᶜ fun i ↦ simplicialOvercategory (SSet.const (U i) : (Δ[0] : SSet.{u + 1}) ⟶ Y)),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const (colimitConeApex q))) r ∧
        (∀ i, IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection (SSet.const (U i)))
          (s i)) ∧
          categoricalEquivalences c ∧ ∀ i, AreHomotopic (r ≫ c ≫ Pi.π _ i) (s i) := by
  change SliceProduct U (colimitConeApex q)
  let J := ULift.{u + 2} ι
  have : Small.{u} J := small_map Equiv.ulift
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let f : Discrete J ⥤ Discrete ι := Discrete.functor fun a ↦ ⟨a.down⟩
  let g : Discrete ι ⥤ Discrete J := Discrete.functor fun a ↦ ⟨⟨a⟩⟩
  let e : nerve (Discrete J) ≅ L.obj (nerve (Discrete ι)) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun c ↦ ULift.up (c ⋙ f)
        invFun := fun c ↦ c.down ⋙ g
        left_inv := fun _ ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl)
          (fun _ _ _ ↦ Subsingleton.elim _ _)
        right_inv := fun _ ↦ congrArg ULift.up (CategoryTheory.Functor.ext (fun _ ↦ rfl)
          (fun _ _ _ ↦ Subsingleton.elim _ _)) }) (fun _ ↦ rfl)
  let Q : simplicialJoin (nerve (Discrete J)) (Δ[0] : SSet.{u + 2}) ⟶ L.obj Y :=
    simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 _) ≫ IndAmbient.liftCone.{u + 1, u + 2} q
  have := hY.quasicategory_ambient
  have : (L.obj Y).Quasicategory := (quasicategory_ulift_iff Y).2 ‹_›
  have hQ : IsCoproductDiagram Q :=
    (isColimitDiagram_iff_of_iso e _).1 ((IndAmbient.isColimitDiagram_liftCone_iff _).2 hq)
  have hQa : colimitConeApex Q = ULift.up (colimitConeApex q) := by
    have h : simplicialJoinInr _ _ ≫ Q = simplicialJoinInr _ _ ≫ IndAmbient.liftCone q := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (simplicialJoinInr_naturality _ _)).trans ?_)
      exact congrArg (· ≫ _) (Category.id_comp _)
    refine (congrArg SSet.yonedaEquiv (h.trans (IndAmbient.liftCone_point.{u + 1, u + 2} q))).trans
      rfl
  have hQU (i : ι) : (colimitConeDiagram Q).app (op ⦋0⦌) (discreteVertex (ULift.up i)) =
      ULift.up (U i) := by
    have h : colimitConeDiagram Q = e.hom ≫ L.map (discreteDiagram U) := by
      rw [← hU]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (simplicialJoinInl_naturality _ _)).trans ((Category.assoc _ _ _).trans ?_))
      exact congrArg (e.hom ≫ ·) (IndAmbient.liftCone_diagram.{u + 1, u + 2} q)
    rw [h]
    exact congrArg ULift.up (discreteDiagram_app_zero U i)
  have h := sliceProduct_of_isCoproductDiagram_ulift hY hQ (Equiv.ulift.symm : ι ≃ J)
  rw [hQa] at h
  exact (funext fun i ↦ congrArg ULift.down (hQU i) : (fun i ↦ _) = U) ▸ h

/-- **Étale morphisms out of a coproduct of ∞-topoi.** Let `X = ∏ Xᵢ` be a small product of
∞-topoi. A functor `g : Y ⟶ X` from an ∞-topos is, as an inverse image functor, étale if and only
if all its components `Y ⟶ Xᵢ` are. -/
theorem isEtaleInverseImage_pi_iff {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y)
    {ι : Type (u + 1)} [Small.{u} ι] {X : ι → SSet.{u + 1}}
    (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) {g : Y ⟶ ∏ᶜ X} :
    IsEtaleInverseImage g ↔ ∀ i, IsEtaleInverseImage (g ≫ Pi.π X i) := by
  have hQ (i : ι) := (hX i).quasicategory_ambient
  have := quasicategory_pi_of_factors hQ
  have := hY.quasicategory_ambient
  constructor
  · intro hg i
    obtain ⟨t, ht⟩ := (hX i).connectivityAmbient.exists_isFinal
    exact hg.comp (isEtaleInverseImage_π hX i) ht
  intro hg
  choose U' e he hU using hg
  obtain ⟨U, rfl⟩ : ∃ U : ι → Y _⦋0⦌, U' = fun i ↦ SSet.const (U i) :=
    ⟨fun i ↦ SSet.yonedaEquiv (U' i), funext fun i ↦ by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  have : FunctorToTypes.Small.{u} (nerve (Discrete ι)) := small_nerve_discrete
  obtain ⟨q, hq, hc⟩ : ∃ q : simplicialJoin (nerve (Discrete ι)) (Δ[0] : SSet.{u + 1}) ⟶ Y,
    simplicialJoinInl _ _ ≫ q = discreteDiagram U ∧ IsCoproductDiagram q :=
      hY.admitsSmallColimits (discreteDiagram U)
  obtain ⟨r, s, c, hr, hs, hc, hrs⟩ :=
    exists_sliceEquivalence_pi_of_isCoproductDiagram hY hc hq
  have hS (i : ι) := quasicategory_simplicialOvercategory
    (SSet.const (U i) : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  have := quasicategory_pi_of_factors hS
  have := quasicategory_simplicialOvercategory
    (SSet.const (colimitConeApex q) : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  obtain ⟨c', h₁, h₂⟩ := exists_homotopyInverse'' hc
  obtain ⟨-, hE, -, -⟩ := exists_inverse_piMap hQ hS he
  refine ⟨SSet.const (colimitConeApex q), Limits.Pi.map e ≫ c', categoricalEquivalences.comp_mem _ _
    hE (categoricalEquivalences_of_inverse h₂ h₁), hr.of_areHomotopic_right ?_⟩
  have h : AreHomotopic (r ≫ c) (g ≫ Limits.Pi.map e) := (areHomotopic_pi_iff hS).2 fun i ↦ by
    have h' := (hrs i).trans ((hs i).areHomotopic_rightAdjoint (hU i))
    simpa only [Category.assoc, Limits.Pi.map_π] using h'
  have h' := (h₁.comp_left r).symm.trans
    (by simpa only [Category.assoc] using h.comp_right c')
  simpa only [Category.comp_id] using h'

end

end HigherToposTheory
