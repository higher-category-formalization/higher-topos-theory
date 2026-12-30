module

public import HigherToposTheory.Chapter3.MarkedStraighteningRestriction
public import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import HigherToposTheory.Chapter3.MarkedAnodyneReplacement
import all HigherToposTheory.Chapter3.MarkedStraighteningFibers
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open CartesianMonoidalCategory (snd lift)
open scoped Simplicial MonoidalCategory

public section

set_option backward.isDefEq.respectTransparency false

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)

private abbrev St := coherentMarkedStraighteningFunctor φ

private theorem markedAnodyne_comp_of_iso {A V W : MarkedSSet.{u}} (e : A ≅ V) (f : V ⟶ W)
    (hf : markedAnodyne f) : markedAnodyne (e.hom ≫ f) := by
  rw [markedAnodyne_iff_llp_rlp] at hf ⊢
  exact markedAnodyne.rlp.llp.comp_mem _ _ (MorphismProperty.of_isIso _ _) hf

private def intervalSection (X : MarkedSSetOver S) (x : coherentIso.{u} _⦋0⦌) :
    X.left ⟶ sharp.obj coherentIso.{u} ⊗ X.left :=
  lift (isTerminalSharpPoint.from X.left ≫ sharp.map (SSet.const x)) (𝟙 _)

private theorem intervalSection_markedAnodyne (X : MarkedSSetOver S)
    (x : coherentIso.{u} _⦋0⦌) : markedAnodyne (intervalSection X x) := by
  let M := X.left
  let c : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} := SSet.const x
  let e : M ≅ sharp.obj (Δ[0] : SSet.{u}) ⊗ M :=
    { hom := lift (isTerminalSharpPoint.from M) (𝟙 M)
      inv := snd _ _
      hom_inv_id := by simp
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact isTerminalSharpPoint.hom_ext _ _
        · simp }
  have h : e.hom ≫ sharp.map c ▷ M = intervalSection X x := by
    change lift (isTerminalSharpPoint.from M) (𝟙 M) ≫ sharp.map c ▷ M =
      lift (isTerminalSharpPoint.from M ≫ sharp.map c) (𝟙 M)
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← h]
  exact markedAnodyne_comp_of_iso e _ (markedAnodyne_whiskerRight
    (markedAnodyne_sharp_map_of_rightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_coherentIso x))) _)

variable [ModelCategory (MarkedSimplicialPresheafDiagram B)]

private theorem markedStraightening_weakEquivalence_of_markedAnodyne
    (hF : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B)
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) (hf : markedAnodyne f.left) :
    WeakEquivalence ((St φ).map f) := by
  have h : trivialCofibrations (MarkedSimplicialPresheafDiagram B) ((St φ).map f) := by
    rw [← fibrations_llp, hF]
    exact coherentMarkedStraightening_map_projectiveTrivialCofibration φ f hf
  exact ((mem_trivialCofibrations_iff _).1 h).2

private theorem markedStraightening_map_eq_in_localization_of_strongHomotopy
    (hF : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B)
    {X Y : MarkedSSetOver S} {f g : X ⟶ Y} (hY : markedAnodyne.rlp Y.hom)
    (h : StronglyHomotopic f g) :
    (weakEquivalences (MarkedSimplicialPresheafDiagram B)).Q.map ((St φ).map f) =
      (weakEquivalences (MarkedSimplicialPresheafDiagram B)).Q.map ((St φ).map g) := by
  let L := St φ ⋙ (weakEquivalences (MarkedSimplicialPresheafDiagram B)).Q
  obtain ⟨k, h₀, h₁⟩ := (stronglyHomotopic_iff_coherentIso f g).1 h
  have : coherentIso.{u}.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)
  let k' : coherentIso.{u} ⟶ (sharpMapOver X Y : SSet.{u}) :=
    Subcomplex.lift k (by
      rw [sharpMapOver_eq_equivalenceCore X hY]
      exact SSet.range_le_equivalenceCore_of_kanComplex k)
  have hk : k' ≫ (sharpMapOver X Y).ι = k := Subcomplex.lift_ι _ _
  let H := sharpMapOverEquiv coherentIso.{u} X Y k'
  let C : MarkedSSetOver S := Over.mk (snd (sharp.obj coherentIso.{u}) X.left ≫ X.hom)
  let a : C ⟶ Y := Over.homMk H.1 H.2
  let p : C ⟶ X := Over.homMk (snd _ _) rfl
  let j (x : coherentIso.{u} _⦋0⦌) : X ⟶ C :=
    Over.homMk (intervalSection X x) (by simp [C, intervalSection])
  have hp (x : coherentIso.{u} _⦋0⦌) : j x ≫ p = 𝟙 X :=
    Over.OverMorphism.ext (CartesianMonoidalCategory.lift_snd _ _)
  have hEnds (x : coherentIso.{u} _⦋0⦌) (b : X ⟶ Y)
      (hb : SSet.const x ≫ k = flatMapOverVertexEquiv X Y b) : j x ≫ a = b := by
    have hT := flatMapOverEquiv_comp_parameter X Y (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _) k
    rw [hb, flatMapOverEquiv_vertex, ← hk, flatMapOverEquiv_comp_sharpMapOver_ι] at hT
    have he : (lift (isTerminalFlatStdSimplexZero.from X.left) (𝟙 X.left)) ≫
        flat.map (SSet.const x) ▷ X.left ≫ flatToSharp.app coherentIso.{u} ▷ X.left =
        intervalSection X x := by
      apply MarkedSSet.hom_ext
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [intervalSection, comp_hom,
          MarkedSSet.lift_hom, SSet.comp_const]
    apply Over.OverMorphism.ext
    change intervalSection X x ≫ H.1 = b.left
    rw [← he]
    simp only [Category.assoc]
    rw [← hT, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  have hj (x : coherentIso.{u} _⦋0⦌) : IsIso (L.map (j x)) := by
    have := markedStraightening_weakEquivalence_of_markedAnodyne φ hF (j x)
      (intervalSection_markedAnodyne X x)
    exact (weakEquivalence_iff_localization_isIso _).1 this
  have hP : IsIso (L.map p) := by
    have := hj coherentIso.x₀
    exact (isIso_comp_left_iff (L.map (j coherentIso.x₀)) _).1 (by
      rw [← CategoryTheory.Functor.map_comp, hp, CategoryTheory.Functor.map_id]
      infer_instance)
  have heq : L.map (j coherentIso.x₀) = L.map (j coherentIso.x₁) := by
    apply (cancel_mono (L.map p)).1
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hp, hp]
  change L.map f = L.map g
  rw [← hEnds _ _ h₀, ← hEnds _ _ h₁, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, heq]

private theorem markedStraightening_weakEquivalence_of_natural
    (hF : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B)
    {A C : SSet.{u}} {p : A ⟶ S} {q : C ⟶ S}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (hf : IsCartesianEquivalence f) : WeakEquivalence ((St φ).map f) := by
  obtain ⟨g, h₁, h₂⟩ := (isCartesianEquivalence_iff_exists_strongInverse hp hq f).1 hf
  let L := St φ ⋙ (weakEquivalences (MarkedSimplicialPresheafDiagram B)).Q
  apply (weakEquivalence_iff_localization_isIso _).2
  change IsIso (L.map f)
  refine ⟨L.map g, ?_, ?_⟩
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id L]
    exact markedStraightening_map_eq_in_localization_of_strongHomotopy φ hF
      (rlp_markedAnodyne_naturalHom hp) h₁
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id L]
    exact markedStraightening_map_eq_in_localization_of_strongHomotopy φ hF
      (rlp_markedAnodyne_naturalHom hq) h₂

private theorem markedStraightening_weakEquivalence_of_fibrant
    (hF : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B)
    {X Y : MarkedSSetOver S} (hX : IsCartesianFibrant X) (hY : IsCartesianFibrant Y)
    (f : X ⟶ Y) (hf : IsCartesianEquivalence f) : WeakEquivalence ((St φ).map f) := by
  obtain ⟨A, p, hp, ⟨e⟩⟩ := (isCartesianFibrant_iff_exists_iso_natural X).1 hX
  obtain ⟨C, q, hq, ⟨d⟩⟩ := (isCartesianFibrant_iff_exists_iso_natural Y).1 hY
  let g := e.inv ≫ f ≫ d.hom
  have he : f ≫ d.hom = e.hom ≫ g := by simp [g]
  have hg : IsCartesianEquivalence g := (iff_of_square (cartesianEquivalences _)
    (isCartesianEquivalence_of_isIso e.hom) (isCartesianEquivalence_of_isIso d.hom) he).1 hf
  have hw := markedStraightening_weakEquivalence_of_natural φ hF hp hq g hg
  have hEq := congrArg ((St φ).map) he
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hEq
  exact (weakEquivalence_postcomp_iff _ ((St φ).map d.hom)).1 (hEq.symm ▸ inferInstanceAs
    (WeakEquivalence ((St φ).map e.hom ≫ (St φ).map g)))

private theorem replacement_fibrant {X : MarkedSSetOver S} :
    IsCartesianFibrant ((markedAnodyneReplacement S).obj X) := by
  let R := markedAnodyneReplacement S
  obtain ⟨hp, hm⟩ := markedAnodyneReplacement_exists_eq_natural X
  apply (isCartesianFibrant_iff_exists_iso_natural _).2
  refine ⟨(R.obj X).left.obj, (R.obj X).hom.hom, hp, ⟨Over.isoMk (eqToIso hm) ?_⟩⟩
  apply MarkedSSet.hom_ext
  have hId : (eqToHom hm).hom = 𝟙 (R.obj X).left.obj := by
    change MarkedSSet.forget.map (eqToHom hm) = _
    rw [eqToHom_map]
    rfl
  exact (congrArg (· ≫ (R.obj X).hom.hom) hId).trans (Category.id_comp _)

/-- Marked straightening preserves the Cartesian weak class when the target
model has the projective fibrations. The marked coherent interval gives
the homotopy argument independently of a comparison for arbitrary
products. -/
theorem coherentMarkedStraightening_weakEquivalence
    (hF : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B)
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) (hf : IsCartesianEquivalence f) :
    WeakEquivalence ((coherentMarkedStraighteningFunctor φ).map f) := by
  let R := markedAnodyneReplacement S
  let η := markedAnodyneReplacementUnit S
  have hη (Z : MarkedSSetOver S) := markedAnodyneReplacementUnit_markedAnodyne Z
  have hEq : f ≫ η.app Y = η.app X ≫ R.map f := η.naturality f
  let W := cartesianEquivalences S
  have hWeak (Z : MarkedSSetOver S) : W (η.app Z) :=
    isCartesianEquivalence_of_markedAnodyne _ (hη Z)
  have hf' : W (R.map f) := W.of_precomp (η.app X) _ (hWeak X)
    (hEq ▸ W.comp_mem _ _ hf (hWeak Y))
  have := markedStraightening_weakEquivalence_of_fibrant φ hF replacement_fibrant
    replacement_fibrant (R.map f) hf'
  have hηWeak (Z : MarkedSSetOver S) : WeakEquivalence ((St φ).map (η.app Z)) :=
    markedStraightening_weakEquivalence_of_markedAnodyne φ hF _ (hη Z)
  have he := congrArg ((St φ).map) hEq
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at he
  have := hηWeak X
  have := hηWeak Y
  apply (weakEquivalence_postcomp_iff _ ((St φ).map (η.app Y))).1
  rw [he]
  infer_instance

/-- The original marked adjunction is Quillen for model categories equipped
with the Cartesian and enriched projective classes. -/
theorem coherentMarkedStraightening_isQuillenAdjunction
    [ModelCategory (MarkedSSetOver S)]
    (hCS : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hWS : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hCB : HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B) = projectiveCofibrations B)
    (hFB : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B) :
    IsQuillenAdjunction (coherentMarkedStraighteningAdjunction φ) where
  map_cofibration := by
    intro X Y f hf
    rw [hCS] at hf
    rw [hCB]
    exact coherentMarkedStraightening_map_projectiveCofibration φ f hf
  map_trivialCofibration := by
    intro X Y f hf
    obtain ⟨hC, hW⟩ := (mem_trivialCofibrations_iff f).1 hf
    have hc := (cofibration_iff f).1 hC
    have hw := (weakEquivalence_iff f).1 hW
    rw [hCS] at hc
    rw [hWS] at hw
    refine (mem_trivialCofibrations_iff _).2 ⟨(cofibration_iff _).2 ?_,
      coherentMarkedStraightening_weakEquivalence φ hFB f hw⟩
    rw [hCB]
    exact coherentMarkedStraightening_map_projectiveCofibration φ f hc

end

end HigherToposTheory
