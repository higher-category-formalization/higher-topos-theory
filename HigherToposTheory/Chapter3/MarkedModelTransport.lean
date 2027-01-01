module

public import HigherToposTheory.Chapter3.MarkedCartesianModel
import all HigherToposTheory.Chapter3.MarkedCartesianModel
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import all HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
public import HigherToposTheory.Chapter3.MarkedOppositeMappingSpaces

/-!
# Absolute and coCartesian marked model structures

The slice over the point recovers the absolute marked model by equivalence
of categories. Taking simplicial opposites transports the Cartesian model
over the opposite base to the coCartesian model over the given base.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial

universe u v r s

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem hasFactorization_inverseImage_equivalence
    {C : Type u} [Category.{v} C] {D : Type r} [Category.{s} D]
    (F : C ⥤ D) [F.IsEquivalence] (L R : MorphismProperty D)
    [L.RespectsIso] [R.RespectsIso] [HasFactorization L R] :
    HasFactorization (L.inverseImage F) (R.inverseImage F) := inferInstance

private theorem isWeakFactorizationSystem_inverseImage_equivalence
    {C : Type u} [Category.{v} C] {D : Type r} [Category.{s} D]
    (F : C ⥤ D) [F.IsEquivalence] (L R : MorphismProperty D)
    [IsWeakFactorizationSystem L R] :
    IsWeakFactorizationSystem (L.inverseImage F) (R.inverseImage F) := by
  let : L.RespectsIso := by rw [← llp_eq_of_wfs L R]; infer_instance
  let : R.RespectsIso := by rw [← rlp_eq_of_wfs L R]; infer_instance
  let : L.IsStableUnderRetracts := by rw [← llp_eq_of_wfs L R]; infer_instance
  let : R.IsStableUnderRetracts := by rw [← rlp_eq_of_wfs L R]; infer_instance
  let : HasFactorization (L.inverseImage F) (R.inverseImage F) :=
    hasFactorization_inverseImage_equivalence F L R
  exact .mk' _ _ (fun i p hi hp ↦ (Functor.hasLiftingProperty_iff_of_isEquivalence F i p).1
    (hasLiftingProperty_of_wfs _ _ hi hp))

@[instance_reducible]
private def modelCategoryInverseImageEquivalence
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    {D : Type r} [Category.{s} D] [ModelCategory D]
    (F : C ⥤ D) [F.IsEquivalence] : ModelCategory C := by
  let : CategoryWithCofibrations C := ⟨(HomotopicalAlgebra.cofibrations D).inverseImage F⟩
  let : CategoryWithFibrations C := ⟨(fibrations D).inverseImage F⟩
  let : CategoryWithWeakEquivalences C := ⟨(weakEquivalences D).inverseImage F⟩
  let : (weakEquivalences C).HasTwoOutOfThreeProperty :=
    inferInstanceAs ((weakEquivalences D).inverseImage F).HasTwoOutOfThreeProperty
  let : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) :=
    isWeakFactorizationSystem_inverseImage_equivalence F (trivialCofibrations D) (fibrations D)
  let : IsWeakFactorizationSystem (HomotopicalAlgebra.cofibrations C) (trivialFibrations C) :=
    isWeakFactorizationSystem_inverseImage_equivalence F (HomotopicalAlgebra.cofibrations D)
      (trivialFibrations D)
  exact ModelCategory.mk' C

private theorem isFibrant_modelCategoryInverseImageEquivalence_iff
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]
    {D : Type r} [Category.{s} D] [ModelCategory D]
    (F : C ⥤ D) [F.IsEquivalence] (X : C) :
    letI := modelCategoryInverseImageEquivalence F
    IsFibrant X ↔ IsFibrant (F.obj X) := by
  let : ModelCategory C := modelCategoryInverseImageEquivalence F
  let p := F.map (terminal.from X)
  have hY := terminalIsTerminal.isTerminalObj F (⊤_ C)
  refine Iff.trans ?_ (isFibrant_iff_of_isTerminal p hY).symm
  rw [isFibrant_iff, fibration_iff, fibration_iff]
  rfl

private theorem exists_small_rlp_inverseImage_equivalence
    {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
    (F : C ⥤ D) [F.IsEquivalence] (J : MorphismProperty D) [IsSmall.{u} J] :
    ∃ G : MorphismProperty C, IsSmall.{u} G ∧ G.rlp = J.rlp.inverseImage F := by
  let E := F.asEquivalence
  let G := ofHoms fun j : J.toSet ↦ E.inverse.map j.val.hom
  refine ⟨G, isSmall_ofHoms _, ?_⟩
  have h {A B : C} (p : A ⟶ B) (j : J.toSet) :
      HasLiftingProperty (E.inverse.map j.val.hom) p ↔ HasLiftingProperty j.val.hom (F.map p) := by
    let e : Arrow.mk (F.map (E.inverse.map j.val.hom)) ≅ Arrow.mk j.val.hom :=
      Arrow.isoMk (E.counitIso.app j.val.left) (E.counitIso.app j.val.right)
        (by
          have h := E.counitIso.hom.naturality j.val.hom
          change F.map (E.inverse.map j.val.hom) ≫ E.counitIso.hom.app j.val.right =
            E.counitIso.hom.app j.val.left ≫ j.val.hom at h
          exact h.symm)
    exact (Functor.hasLiftingProperty_iff_of_isEquivalence F _ _).symm.trans
      (HasLiftingProperty.iff_of_arrow_iso_left e (F.map p))
  ext A B p
  constructor
  · intro hp X Y j hj
    let a : J.toSet := ⟨Arrow.mk j, hj⟩
    exact (h p a).1 (hp _ (ofHoms.mk a))
  · rintro hp X Y j ⟨a⟩
    exact (h p a).2 (hp _ a.property)

namespace MarkedSSet

private theorem isFibrant_cartesian_iff {S : SSet.{u}} [ModelCategory (MarkedSSetOver S)]
    (hF : fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cartesianEquivalences S).rlp)
    (X : MarkedSSetOver S) :
    IsFibrant X ↔ markedAnodyne.rlp X.hom := by
  rw [isFibrant_iff, fibration_iff, hF]
  constructor
  · intro h
    apply IsCartesianFibrant.rlp_markedAnodyne
    intro A B i hi hw a
    let sq : CommSq a i (terminal.from X) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
    obtain ⟨l⟩ := ((h i ⟨hi, hw⟩).sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_left⟩
  · intro h
    obtain ⟨hp, hm⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 h
    let X' := MarkedSSetOver.mk (natural X.hom.hom hp) X.hom.hom
    let e : X ≅ X' := Over.isoMk (eqToIso hm) (by
      apply hom_ext
      have hu : (eqToHom hm).hom = 𝟙 X.left.obj := by
        change forget.map (eqToHom hm) = _
        rw [eqToHom_map]
        rfl
      change (eqToHom hm).hom ≫ X.hom.hom = X.hom.hom
      exact (congrArg (· ≫ X.hom.hom) hu).trans (Category.id_comp _))
    have hF' := (isCartesianFibrant_natural X.hom.hom hp).of_iso e
    intro A B i hi
    refine ⟨fun {a b} _ ↦ ?_⟩
    obtain ⟨l, hl⟩ := hF' i hi.1 hi.2 a
    exact ⟨⟨l, hl, terminal.hom_ext _ _⟩⟩

private theorem rlp_overPointFunctor_iff_naturallyMarked (A : MarkedSSet.{u}) :
    markedAnodyne.rlp (overPointFunctor.obj A).hom ↔ A.obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ A.obj,
        e ∈ A.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  let p : A.obj ⟶ (Δ[0] : SSet.{u}) := (overPointFunctor.obj A).hom.hom
  change markedAnodyne.rlp ((sharpHomEquiv A (Δ[0] : SSet.{u})).symm p) ↔ _
  rw [rlp_markedAnodyne_toSharp_iff_eq_natural]
  constructor
  · rintro ⟨hp, hM⟩
    let : InnerFibration p := hp.innerFibration
    let : A.obj.Quasicategory := SSet.quasicategory_of_innerFibration p
    have hm (e : (Δ[1] : SSet.{u}) ⟶ A.obj) :
        e ∈ A.marked ↔ e ∈ (natural p hp).marked := by
      let A' := natural p hp
      change A = A' at hM
      let m : (B : MarkedSSet.{u}) → Prop := fun B ↦
        ∃ h : B.obj = A.obj, e ≫ eqToHom h.symm ∈ B.marked
      have hA : m A ↔ e ∈ A.marked := by simp [m]
      have hA' : m A' ↔ e ∈ A'.marked := by
        constructor
        · rintro ⟨h, hm⟩
          have h₀ : h = rfl := Subsingleton.elim _ _
          simpa only [h₀, eqToHom_refl, Category.comp_id] using hm
        · intro hm
          exact ⟨rfl, (Category.comp_id e).symm ▸ hm⟩
      exact hA.symm.trans ((Iff.of_eq (congrArg m hM)).trans hA')
    exact ⟨inferInstance, fun e ↦ (hm e).trans
      (mem_natural_iff_invStruct_terminal p hp stdSimplex.isTerminalObj₀ e)⟩
  · rintro ⟨hQ, hM⟩
    let : A.obj.Quasicategory := hQ
    have hp : IsCartesianFibration p := isCartesianFibration_toPoint _
    refine ⟨hp, ?_⟩
    have hm : A.marked = (natural p hp).marked := Set.ext fun e ↦
      (hM e).trans (mem_natural_iff_invStruct_terminal p hp stdSimplex.isTerminalObj₀ e).symm
    obtain ⟨obj, marked, cm⟩ := A
    change marked = {e | IsCartesianEdge p e} at hm
    change MarkedSSet.mk obj marked cm = MarkedSSet.mk obj _ _
    simpa only [MarkedSSet.mk.injEq, heq_eq_eq, true_and] using hm

private theorem overPointFunctor_isEquivalence :
    overPointFunctor.{u}.IsEquivalence := by
  let U := Over.forget (sharp.obj (Δ[0] : SSet.{u}))
  let i : 𝟭 MarkedSSet.{u} ≅ overPointFunctor ⋙ U :=
    NatIso.ofComponents (fun A ↦ Iso.refl A) (by
      intro A B f
      change f ≫ 𝟙 B = 𝟙 A ≫ f
      rw [Category.comp_id, Category.id_comp])
  let e : U ⋙ overPointFunctor ≅ 𝟭 (MarkedSSetOver (Δ[0] : SSet.{u})) :=
    NatIso.ofComponents (fun A ↦ Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _))
      (by
        intro A B f
        apply Over.OverMorphism.ext
        change f.left ≫ 𝟙 B.left = 𝟙 A.left ≫ f.left
        rw [Category.comp_id, Category.id_comp])
  exact Functor.IsEquivalence.mk' U i e

/-- The actual absolute marked model category, obtained from the Cartesian
model over the standard point. -/
public theorem exists_absoluteMarkedModelCategory :
    ∃ M : ModelCategory MarkedSSet.{u}, letI := M
      HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations ∧
      weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences ∧
      fibrations MarkedSSet.{u} = (MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp ∧
      (∀ A : MarkedSSet.{u}, IsFibrant A ↔ A.obj.Quasicategory ∧
        ∀ e : (Δ[1] : SSet.{u}) ⟶ A.obj,
          e ∈ A.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) ∧
      ∃ G : MorphismProperty MarkedSSet.{u}, IsSmall.{u} G ∧ G.rlp = fibrations MarkedSSet.{u} := by
  obtain ⟨M, _, hC, hW, hF, J, _, hJ⟩ := exists_cartesianModelCategory (Δ[0] : SSet.{u})
  let : ModelCategory (MarkedSSetOver (Δ[0] : SSet.{u})) := M
  let : overPointFunctor.{u}.IsEquivalence := overPointFunctor_isEquivalence
  let R := modelCategoryInverseImageEquivalence overPointFunctor.{u}
  let : ModelCategory MarkedSSet.{u} := R
  have hc : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations := by
    change (HomotopicalAlgebra.cofibrations _).inverseImage overPointFunctor.{u} = _
    rw [hC]
    rfl
  have hw : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences := by
    change (weakEquivalences _).inverseImage overPointFunctor.{u} = _
    rw [hW]
    rfl
  refine ⟨R, hc, hw, ?_, ?_, ?_⟩
  · rw [← hc, ← hw]
    exact (trivialCofibrations_rlp (C := _)).symm
  · intro A
    exact (isFibrant_modelCategoryInverseImageEquivalence_iff overPointFunctor A).trans
      ((isFibrant_cartesian_iff hF _).trans (rlp_overPointFunctor_iff_naturallyMarked A))
  · obtain ⟨G, hG, hf⟩ := exists_small_rlp_inverseImage_equivalence overPointFunctor J
    have hJR : J.rlp = fibrations (MarkedSSetOver (Δ[0] : SSet.{u})) := by
      rw [← rlp_weakSaturation, ← hJ, trivialCofibrations_rlp]
    exact ⟨G, hG, hf.trans (congrArg (·.inverseImage overPointFunctor) hJR)⟩

/-- Opposition is an equivalence on the actual sharply marked slices. -/
public theorem oppositeOver_isEquivalence (S : SSet.{u}) : (oppositeOver S).IsEquivalence := by
  let : oppositeFunctor.{u}.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  let F := Over.post (X := sharp.obj S) oppositeFunctor ⋙ Over.map (sharpOppositeIso S).hom
  let e : oppositeOver S ≅ F := NatIso.ofComponents
    (fun X ↦ Over.isoMk (Iso.refl _) (Category.id_comp _))
    (by
      intro X Y f
      apply Over.OverMorphism.ext
      change oppositeFunctor.map f.left ≫ 𝟙 _ = 𝟙 _ ≫ oppositeFunctor.map f.left
      rw [Category.comp_id, Category.id_comp])
  exact Functor.isEquivalence_of_iso e.symm

/-- The coCartesian weak equivalences in the actual sharply marked slice. -/
@[expose] public def cocartesianEquivalences (S : SSet.{u}) : MorphismProperty (MarkedSSetOver S) :=
  (cartesianEquivalences S.op).inverseImage (oppositeOver S)

private theorem cofibrationsOver_opposite_iff {S : SSet.{u}} {X Y : MarkedSSetOver S}
    (f : X ⟶ Y) : cofibrationsOver S.op ((oppositeOver S).map f) ↔ cofibrationsOver S f := by
  change MarkedSSet.cofibrations ((oppositeOver S).map f).left ↔ MarkedSSet.cofibrations f.left
  rw [cofibrations_iff, cofibrations_iff]
  change Mono (SSet.opFunctor.map f.left.hom) ↔ Mono f.left.hom
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact ⟨fun h ↦ SSet.opFunctor.mono_of_mono_map h, fun _ ↦ inferInstance⟩

/-- The actual coCartesian model category over the original simplicial base. -/
public theorem exists_cocartesianModelCategory (S : SSet.{u}) :
    ∃ M : ModelCategory (MarkedSSetOver S), letI := M
      HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S ∧
      weakEquivalences (MarkedSSetOver S) = cocartesianEquivalences S ∧
      fibrations (MarkedSSetOver S) = (cofibrationsOver S ⊓ cocartesianEquivalences S).rlp ∧
      (∀ X : MarkedSSetOver S, IsFibrant X ↔ markedAnodyne.rlp (oppositeFunctor.map X.hom)) := by
  obtain ⟨M, _, hC, hW, hF, _⟩ := exists_cartesianModelCategory S.op
  let : ModelCategory (MarkedSSetOver S.op) := M
  let : (oppositeOver S).IsEquivalence := oppositeOver_isEquivalence S
  let R := modelCategoryInverseImageEquivalence (oppositeOver S)
  let : ModelCategory (MarkedSSetOver S) := R
  have hc : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S := by
    change (HomotopicalAlgebra.cofibrations _).inverseImage (oppositeOver S) = _
    rw [hC]
    ext A B f
    exact cofibrationsOver_opposite_iff f
  have hw : weakEquivalences (MarkedSSetOver S) = cocartesianEquivalences S := by
    change (weakEquivalences _).inverseImage (oppositeOver S) = _
    rw [hW]
    rfl
  refine ⟨R, hc, hw, ?_, ?_⟩
  · rw [← hc, ← hw]
    exact (trivialCofibrations_rlp (C := _)).symm
  · intro X
    refine (isFibrant_modelCategoryInverseImageEquivalence_iff (oppositeOver S) X).trans
      ((isFibrant_cartesian_iff hF _).trans ?_)
    change markedAnodyne.rlp (oppositeFunctor.map X.hom ≫ (sharpOppositeIso S).hom) ↔ _
    exact markedAnodyne.rlp.cancel_right_of_respectsIso _ _

end MarkedSSet

end

end HigherToposTheory
