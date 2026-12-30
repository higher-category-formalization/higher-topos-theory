module

public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementCoreConstruction
public import HigherToposTheory.Chapter1.SmallObjectPresentableIteration

/-! # Small object tests at a common rank in a shared-core enlargement -/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra SmallObject

namespace HigherToposTheory.EnrichedModel.SharedSmallCore

universe w v u u'

variable {C : Type u} {D : Type u'} [Category.{w} C] [Category.{max w v} D]
  {F : C ⥤ D}

/-- The images of the specified generating arrows in the enlarged category. -/
abbrev imageGenerators (F : C ⥤ D) (G : MorphismProperty C) : MorphismProperty D :=
  MorphismProperty.ofHoms (fun a : G.toSet ↦ F.map a.1.hom)

private theorem imageGenerator_surjective (G : MorphismProperty C) :
    Function.Surjective (fun a : G.toSet ↦
      (⟨Arrow.mk (F.map a.1.hom), ⟨a⟩⟩ : (imageGenerators F G).toSet)) := by
  rintro ⟨⟨X, Y, f⟩, hf⟩
  obtain ⟨a, ha⟩ := (MorphismProperty.ofHoms_iff _ _).1 hf
  exact ⟨a, Subtype.ext ha.symm⟩

/-- An original right lifting test is equivalent to its enlarged test on an image arrow. -/
theorem imageGenerators_rlp_map_iff (ff : F.FullyFaithful)
    (G : MorphismProperty C) {X Y : C} (p : X ⟶ Y) :
    (imageGenerators F G).rlp (F.map p) ↔ G.rlp p := by
  constructor
  · intro hp A B i hi
    have hl := hp (F.map i) (MorphismProperty.ofHoms.mk (⟨Arrow.mk i, hi⟩ : G.toSet))
    constructor
    intro f g sq
    let sq' : CommSq (F.map f) (F.map i) (F.map p) (F.map g) :=
      ⟨by rw [← F.map_comp, ← F.map_comp, sq.w]⟩
    obtain ⟨m⟩ := (hl.sq_hasLift sq').exists_lift
    exact CommSq.HasLift.mk' ⟨ff.preimage m.l,
      ff.map_injective (by rw [F.map_comp, ff.map_preimage]; exact m.fac_left),
      ff.map_injective (by rw [F.map_comp, ff.map_preimage]; exact m.fac_right)⟩
  · intro hp A B i hi
    rcases hi with ⟨a⟩
    constructor
    intro f g sq
    let f₀ := ff.preimage f
    let g₀ := ff.preimage g
    have sq₀ : CommSq f₀ a.1.hom p g₀ := ⟨ff.map_injective (by
      rw [F.map_comp, F.map_comp, ff.map_preimage, ff.map_preimage]
      exact sq.w)⟩
    obtain ⟨m⟩ := ((hp a.1.hom a.2).sq_hasLift sq₀).exists_lift
    exact CommSq.HasLift.mk' ⟨F.map m.l,
      by rw [← F.map_comp, m.fac_left, ff.map_preimage],
      by rw [← F.map_comp, m.fac_right, ff.map_preimage]⟩

/-- A left class detected by the enlarged tests reflects to the original left class. -/
theorem rlp_llp_of_imageGenerators_map (ff : F.FullyFaithful)
    (G : MorphismProperty C) {X Y : C} (i : X ⟶ Y)
    (hi : (imageGenerators F G).rlp.llp (F.map i)) : G.rlp.llp i := by
  intro A B p hp
  have hl := hi (F.map p) ((imageGenerators_rlp_map_iff ff G p).2 hp)
  constructor
  intro f g sq
  let sq' : CommSq (F.map f) (F.map i) (F.map p) (F.map g) :=
    ⟨by rw [← F.map_comp, ← F.map_comp, sq.w]⟩
  obtain ⟨m⟩ := (hl.sq_hasLift sq').exists_lift
  exact CommSq.HasLift.mk' ⟨ff.preimage m.l,
    ff.map_injective (by rw [F.map_comp, ff.map_preimage]; exact m.fac_left),
    ff.map_injective (by rw [F.map_comp, ff.map_preimage]; exact m.fac_right)⟩

variable [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} D]
  (h : SharedSmallCore F)

/-- Both generating families and all enlarged hom sets between the lifted
`κ`-presentables fit below a single lifted original regular rank sharply
above the lifted `κ`. -/
theorem exists_commonLiftedSmallObjectRank (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hκ : h.rank ≤ κ) (G : Bool → MorphismProperty C)
    (hG : ∀ b, Small.{w} (G b).toSet) :
    letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    ∃ (μ : Cardinal.{w}) (_ : Fact μ.IsRegular),
      letI : Fact (Cardinal.lift.{v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      (Cardinal.lift.{v, w} κ).SharplyLT (Cardinal.lift.{v, w} μ) ∧
      (∀ b, HasCardinalLT (imageGenerators F (G b)).toSet (Cardinal.lift.{v, w} μ)) ∧
      (∀ P Q : D, IsCardinalPresentable P (Cardinal.lift.{v, w} κ) →
        IsCardinalPresentable Q (Cardinal.lift.{v, w} κ) →
        HasCardinalLT (P ⟶ Q) (Cardinal.lift.{v, w} μ)) := by
  have : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have := h.isCardinalLocallyPresentable_source
  have : IsCardinalLocallyPresentable C κ := IsCardinalLocallyPresentable.of_le _ hκ
  let P₀ := isCardinalPresentable C κ
  have : ObjectProperty.EssentiallySmall.{w} P₀ := inferInstance
  obtain ⟨ι, A, hA⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w} P₀
  let θHom : Cardinal.{w} := ⨆ i : ι × ι, Cardinal.mk (A i.1 ⟶ A i.2)
  let θGen : Cardinal.{w} := ⨆ b : Bool, have := hG b; Cardinal.mk (Shrink.{w} (G b).toSet)
  let θ := max κ (max θHom θGen)
  have hκθ : κ ≤ θ := le_max_left _ _
  have hωθ : Cardinal.aleph0 ≤ θ := (Fact.out : κ.IsRegular).aleph0_le.trans hκθ
  let μ := Order.succ ((2 : Cardinal.{w}) ^ θ)
  have : Fact μ.IsRegular := ⟨Cardinal.isRegular_succ (hωθ.trans (Cardinal.cantor θ).le)⟩
  have hθμ : θ < μ := (Cardinal.cantor θ).trans (Order.lt_succ _)
  have hμlift : Cardinal.lift.{v, w} μ = Order.succ ((2 : Cardinal.{max w v}) ^ Cardinal.lift.{v, w} θ) := by
    dsimp only [μ]
    rw [Cardinal.lift_succ, Cardinal.lift_power, Cardinal.lift_ofNat]
  have hωlift : Cardinal.aleph0 ≤ Cardinal.lift.{v, w} θ := by
    rw [← Cardinal.lift_aleph0.{v, w}]
    exact Cardinal.lift_le.2 hωθ
  refine ⟨μ, inferInstance, ?_, ?_, ?_⟩
  · have : Fact (Cardinal.lift.{v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    have : Fact (Order.succ ((2 : Cardinal.{max w v}) ^ Cardinal.lift.{v, w} θ)).IsRegular :=
      ⟨Cardinal.isRegular_succ (hωlift.trans (Cardinal.cantor _).le)⟩
    have hcast : ∀ {a b : Cardinal.{max w v}} [Fact a.IsRegular] [Fact b.IsRegular],
        a = b → (Cardinal.lift.{v, w} κ).SharplyLT a →
          (Cardinal.lift.{v, w} κ).SharplyLT b := by
      rintro a _ _ _ rfl h'
      exact h'
    exact hcast hμlift.symm
      (Cardinal.SharplyLT.succ_two_pow_of_le (Cardinal.lift_le.2 hκθ) hωlift)
  · intro b
    have := hG b
    refine HasCardinalLT.of_surjective ?_ _ (imageGenerator_surjective (F := F) (G b))
    rw [hasCardinalLT_lift_iff, hasCardinalLT_iff_of_equiv (equivShrink.{w} (G b).toSet),
      hasCardinalLT_iff_cardinal_mk_lt]
    exact ((le_ciSup (f := fun b : Bool ↦ have := hG b; Cardinal.mk (Shrink.{w} (G b).toSet))
      Cardinal.bddAbove_of_small b).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hθμ
  · intro P Q hP hQ
    obtain ⟨P', ⟨eP⟩⟩ := h.mem_essImage_of_isCardinalPresentable κ hκ P
    obtain ⟨Q', ⟨eQ⟩⟩ := h.mem_essImage_of_isCardinalPresentable κ hκ Q
    have hP' : IsCardinalPresentable (F.obj P') (Cardinal.lift.{v, w} κ) :=
      isCardinalPresentable_of_iso eP.symm _
    have hQ' : IsCardinalPresentable (F.obj Q') (Cardinal.lift.{v, w} κ) :=
      isCardinalPresentable_of_iso eQ.symm _
    have hp : P₀ P' := h.isCardinalPresentable_of_obj κ P'
    have hq : P₀ Q' := h.isCardinalPresentable_of_obj κ Q'
    rw [hA] at hp hq
    obtain ⟨_, ⟨i⟩, ⟨eᵢ⟩⟩ := hp
    obtain ⟨_, ⟨j⟩, ⟨eⱼ⟩⟩ := hq
    rw [← hasCardinalLT_iff_of_equiv ((Iso.homCongr eᵢ.symm eⱼ.symm).trans
        ((h.fullyFaithful.homEquiv : (P' ⟶ Q') ≃ (F.obj P' ⟶ F.obj Q')).trans (Iso.homCongr eP eQ))),
      hasCardinalLT_lift_iff, hasCardinalLT_iff_cardinal_mk_lt]
    exact ((le_ciSup (f := fun i : ι × ι ↦ Cardinal.mk (A i.1 ⟶ A i.2))
      Cardinal.bddAbove_of_small (i, j)).trans
      ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hθμ

/-- Presentability of the endpoints of the original generators gives the
small object argument for their images at the lifted original rank. -/
theorem imageGenerators_isCardinalForSmallObjectArgument (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hκ : h.rank ≤ κ) (G : MorphismProperty C) (hG : Small.{w} G.toSet)
    (hleft : ∀ a : G.toSet, IsCardinalPresentable a.1.left κ) :
    letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    letI := cardinalIterationOrderBot (Cardinal.lift.{v, w} κ)
    (imageGenerators F G).IsCardinalForSmallObjectArgument (Cardinal.lift.{v, w} κ) := by
  let κ' := Cardinal.lift.{v, w} κ
  have : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := cardinalIterationOrderBot κ'
  have : LocallySmall.{max w v} D := locallySmall_self D
  have : Small.{w} (imageGenerators F G).toSet :=
    small_of_surjective (imageGenerator_surjective G)
  have : MorphismProperty.IsSmall.{max w v} (imageGenerators F G) := ⟨small_max_of_small.{w, v}⟩
  refine { preservesColimit := ?_ }
  intro A B X Y i hi f hf
  rcases hi with ⟨a⟩
  have := hleft a
  have := h.isCardinalPresentable_obj κ hκ a.1.left
  have := preservesColimitsOfShape_of_isCardinalPresentable (F.obj a.1.left) κ' κ'.ord.ToType
  infer_instance

/-- The actual small object iterations for both image generating families
preserve presentability at the same lifted original rank. -/
theorem exists_commonLiftedSmallObjectIterationRank (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hκ : h.rank ≤ κ) (G : Bool → MorphismProperty C)
    (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
    (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ) :
    letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    letI := cardinalIterationOrderBot (Cardinal.lift.{v, w} κ)
    ∃ (μ : Cardinal.{w}) (_ : Fact μ.IsRegular),
      letI : Fact (Cardinal.lift.{v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      (Cardinal.lift.{v, w} κ).SharplyLT (Cardinal.lift.{v, w} μ) ∧
      ∀ b, letI := h.imageGenerators_isCardinalForSmallObjectArgument κ hκ
            (G b) (hG b) (hleft b)
          (iteration (imageGenerators F (G b)) (Cardinal.lift.{v, w} κ)).PreservesCardinalPresentable
            (Cardinal.lift.{v, w} μ) := by
  let κ' := Cardinal.lift.{v, w} κ
  have : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := cardinalIterationOrderBot κ'
  have : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have := h.isCardinalLocallyPresentable_target
  have : IsCardinalLocallyPresentable D κ' :=
    IsCardinalLocallyPresentable.of_le _ (Cardinal.lift_le.2 hκ)
  obtain ⟨μ, hμ, hsharp, hsize, hHom⟩ := h.exists_commonLiftedSmallObjectRank κ hκ G hG
  have : Fact (Cardinal.lift.{v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift hμ.out⟩
  refine ⟨μ, hμ, hsharp, fun b ↦ ?_⟩
  let := h.imageGenerators_isCardinalForSmallObjectArgument κ hκ (G b) (hG b) (hleft b)
  refine preservesCardinalPresentable_smallObjectIteration_of_sharplyLT hsharp
    (imageGenerators F (G b)) (hsize b) ?_ ?_ hHom
  · rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    have := hleft b a
    exact h.isCardinalPresentable_obj κ hκ a.1.left
  · rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    have := hright b a
    exact h.isCardinalPresentable_obj κ hκ a.1.right

omit [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} D] in
/-- A factorization of an image arrow through an image object detects the
original weak equivalence by the enlarged trivial fibration test. The
source model supplies the two-out-of-three used in this comparison. -/
theorem weakEquivalences_iff_imageGenerators_rlp_of_factorization [ModelCategory C]
    (ff : F.FullyFaithful) (I J : MorphismProperty C) (hI : I.rlp = trivialFibrations C) (hJ : J.rlp = fibrations C)
    {X Y : C} (f : X ⟶ Y) {Z : D} (i : F.obj X ⟶ Z) (p : Z ⟶ F.obj Y)
    (fac : i ≫ p = F.map f) (hZ : F.essImage Z)
    (hi : (imageGenerators F J).rlp.llp i) (hp : (imageGenerators F J).rlp p) :
    weakEquivalences C f ↔ (imageGenerators F I).rlp p := by
  obtain ⟨Z₀, ⟨e⟩⟩ := hZ
  let i₀ := ff.preimage (i ≫ e.inv)
  let p₀ := ff.preimage (e.hom ≫ p)
  have hmap_i : F.map i₀ = i ≫ e.inv := ff.map_preimage _
  have hmap_p : F.map p₀ = e.hom ≫ p := ff.map_preimage _
  have hfac : i₀ ≫ p₀ = f := ff.map_injective (by
    rw [F.map_comp, hmap_i, hmap_p, Category.assoc, Iso.inv_hom_id_assoc, fac])
  have hi₀ := rlp_llp_of_imageGenerators_map ff J i₀
    (hmap_i.symm ▸ MorphismProperty.RespectsIso.postcomp (imageGenerators F J).rlp.llp e.inv i hi)
  rw [hJ, fibrations_llp] at hi₀
  have hp₀ := (imageGenerators_rlp_map_iff ff J p₀).1
    (hmap_p.symm ▸ MorphismProperty.RespectsIso.precomp (imageGenerators F J).rlp e.hom p hp)
  rw [hJ] at hp₀
  have htest : trivialFibrations C p₀ ↔ (imageGenerators F I).rlp p := by
    rw [← hI, ← imageGenerators_rlp_map_iff ff, hmap_p]
    exact (imageGenerators F I).rlp.cancel_left_of_respectsIso e.hom p
  rw [← htest]
  exact ⟨fun hf ↦ ⟨hp₀,
      (weakEquivalences C).of_precomp i₀ p₀ hi₀.2 (hfac.symm ▸ hf)⟩,
    fun hp₀' ↦ hfac ▸ (weakEquivalences C).comp_mem i₀ p₀ hi₀.2 hp₀'.2⟩

/-- Testing the actual enlarged right factor for trivial fibrancy detects
the source weak equivalence on every image arrow. The old-small iteration
keeps the intermediate object in the essential image. -/
theorem weakEquivalences_iff_imageSmallObjectRight [ModelCategory C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
    (I J : MorphismProperty C) (hI : I.rlp = trivialFibrations C) (hJ : J.rlp = fibrations C)
    (hJsmall : Small.{w} J.toSet)
    (hJleft : ∀ a : J.toSet, IsCardinalPresentable a.1.left κ)
    {X Y : C} (f : X ⟶ Y) :
    letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    letI := cardinalIterationOrderBot (Cardinal.lift.{v, w} κ)
    letI := h.imageGenerators_isCardinalForSmallObjectArgument κ hκ J hJsmall hJleft
    weakEquivalences C f ↔ (imageGenerators F I).rlp
      (πObj (imageGenerators F J) (Cardinal.lift.{v, w} κ) (F.map f)) := by
  let κ' := Cardinal.lift.{v, w} κ
  have : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := cardinalIterationOrderBot κ'
  let J' := imageGenerators F J
  have hsmall : Small.{w} J'.toSet := small_of_surjective (imageGenerator_surjective J)
  have hends : ∀ a : J'.toSet, F.essImage a.1.left ∧ F.essImage a.1.right := by
    rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    exact ⟨⟨a.1.left, ⟨Iso.refl _⟩⟩, ⟨a.1.right, ⟨Iso.refl _⟩⟩⟩
  let hCard := h.imageGenerators_isCardinalForSmallObjectArgument κ hκ J hJsmall hJleft
  have hZ : F.essImage (obj J' κ' (F.map f)) :=
    h.mem_essImage_smallObject_Z J' hsmall hends κ hCard (Arrow.mk (F.map f))
      ⟨X, ⟨Iso.refl _⟩⟩ ⟨Y, ⟨Iso.refl _⟩⟩
  exact weakEquivalences_iff_imageGenerators_rlp_of_factorization h.fullyFaithful
    I J hI hJ f (ιObj J' κ' (F.map f)) (πObj J' κ' (F.map f))
    (ιObj_πObj J' κ' (F.map f)) hZ (llp_rlp_ιObj J' κ' (F.map f)) (rlp_πObj J' κ' (F.map f))

end HigherToposTheory.EnrichedModel.SharedSmallCore
