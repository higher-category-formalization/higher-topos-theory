module

public import HigherToposTheory.Chapter3.EnrichedModel.TensorWordBoundary

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MorphismProperty

namespace HigherToposTheory.EnrichedModel.WalkingWordGluing

universe v u

variable {V : Type u} [Category.{v} V] [ModelCategory V]

/-- Pushout preserves weak equivalences between objects cofibrant under the common base.
Factor the map from their coproduct under the base to obtain two trivial cofibrations
into a common object. -/
theorem under_weak {A B B' C P P' : V} {i : A ⟶ B} {i' : A ⟶ B'} {j : A ⟶ C}
    {b : B ⟶ P} {c : C ⟶ P} {b' : B' ⟶ P'} {c' : C ⟶ P'}
    (p : IsPushout i j b c) (q : IsPushout i' j b' c')
    (f : B ⟶ B') (hf : i ≫ f = i') (g : P ⟶ P')
    (hgb : b ≫ g = f ≫ b') (hgc : c ≫ g = c')
    [Cofibration i] [Cofibration i'] [WeakEquivalence f] : WeakEquivalence g := by
  let sum := IsPushout.of_hasPushout i i'
  let r := sum.desc f (𝟙 B') (by simpa using hf)
  let d := factorizationData (cofibrations V) (trivialFibrations V) r
  let k := pushout.inl i i' ≫ d.i
  let k' := pushout.inr i i' ≫ d.i
  have hk : i ≫ k = i' ≫ k' := pushout.condition_assoc d.i
  have hkf : k ≫ d.p = f := by
    change (pushout.inl i i' ≫ d.i) ≫ d.p = f
    rw [Category.assoc, d.fac]
    exact sum.inl_desc _ _ _
  have hk'f : k' ≫ d.p = 𝟙 _ := by
    change (pushout.inr i i' ≫ d.i) ≫ d.p = _
    rw [Category.assoc, d.fac]
    exact sum.inr_desc _ _ _
  have hkcof : (cofibrations V) k :=
    comp_mem _ _ _ ((cofibrations V).of_isPushout sum (mem_cofibrations i')) d.hi
  have hk'cof : (cofibrations V) k' :=
    comp_mem _ _ _ ((cofibrations V).of_isPushout sum.flip (mem_cofibrations i)) d.hi
  have hp : (weakEquivalences V) d.p := d.hp.2
  have hkw : (weakEquivalences V) k :=
    of_postcomp _ _ _ hp (by rw [hkf]; exact (weakEquivalence_iff f).mp inferInstance)
  have hk'w : (weakEquivalences V) k' :=
    of_postcomp _ _ _ hp (by rw [hk'f]; exact (weakEquivalences V).id_mem B')
  let po := IsPushout.of_hasPushout (i ≫ k) j
  let po' : IsPushout (i' ≫ k') j (pushout.inl (i ≫ k) j) (pushout.inr (i ≫ k) j) :=
    hk ▸ po
  let l := p.desc (k ≫ pushout.inl (i ≫ k) j) (pushout.inr (i ≫ k) j)
    (by exact (Category.assoc i k _).symm.trans po.w)
  let l' := q.desc (k' ≫ pushout.inl (i ≫ k) j) (pushout.inr (i ≫ k) j)
    (by exact (Category.assoc i' k' _).symm.trans po'.w)
  have el : c ≫ l = pushout.inr (i ≫ k) j := p.inr_desc _ _ _
  have el' : c' ≫ l' = pushout.inr (i ≫ k) j := q.inr_desc _ _ _
  have pl : IsPushout k b (pushout.inl (i ≫ k) j) l :=
    (el.symm ▸ po).of_left (p.inl_desc _ _ _).symm p
  have ql : IsPushout k' b' (pushout.inl (i ≫ k) j) l' :=
    (el'.symm ▸ po').of_left (q.inl_desc _ _ _).symm q
  have hll : (weakEquivalences V) l :=
    ((trivialCofibrations V).of_isPushout pl.flip ⟨hkcof, hkw⟩).2
  have hll' : (weakEquivalences V) l' :=
    ((trivialCofibrations V).of_isPushout ql.flip ⟨hk'cof, hk'w⟩).2
  let s := po.desc (d.p ≫ b') c' (by rw [← Category.assoc, Category.assoc i, hkf, hf, q.w])
  have ls' : l' ≫ s = 𝟙 _ := by
    apply q.hom_ext
    · rw [Category.comp_id, q.inl_desc_assoc, Category.assoc, po.inl_desc, ← Category.assoc, hk'f,
        Category.id_comp]
    · rw [Category.comp_id, q.inr_desc_assoc, po.inr_desc]
  have ls : l ≫ s = g := by
    apply p.hom_ext
    · rw [p.inl_desc_assoc, Category.assoc, po.inl_desc, ← Category.assoc, hkf, hgb]
    · rw [p.inr_desc_assoc, po.inr_desc, hgc]
  have hs : (weakEquivalences V) s := of_precomp _ _ _ hll'
    (by rw [ls']; exact (weakEquivalences V).id_mem P')
  exact (weakEquivalence_iff _).mpr (ls ▸ comp_mem _ _ _ hll hs)

/-- Gluing for actual maps of two pushouts when the corresponding first legs
are cofibrations and the three input maps are weak equivalences. -/
theorem compare {A B C P A' B' C' P' : V} {i : A ⟶ B} {j : A ⟶ C}
    {b : B ⟶ P} {c : C ⟶ P} {i' : A' ⟶ B'} {j' : A' ⟶ C'}
    {b' : B' ⟶ P'} {c' : C' ⟶ P'} (p : IsPushout i j b c) (q : IsPushout i' j' b' c')
    (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C') (δ : P ⟶ P')
    (hi : i ≫ β = α ≫ i') (hj : j ≫ γ = α ≫ j')
    (hb : b ≫ δ = β ≫ b') (hc : c ≫ δ = γ ≫ c')
    (allCofibrant : ∀ Z : V, IsCofibrant Z)
    [Cofibration i] [Cofibration i'] [WeakEquivalence α] [WeakEquivalence β] [WeakEquivalence γ] :
    WeakEquivalence δ := by
  let a := IsPushout.of_hasPushout i α
  let β' := a.desc β i' hi
  have β'right : pushout.inr i α ≫ β' = i' := a.inr_desc _ _ _
  have : IsCofibrant A := allCofibrant A
  have : IsCofibrant A' := allCofibrant A'
  have : IsCofibrant C := allCofibrant C
  have : IsCofibrant C' := allCofibrant C'
  have hw : (weakEquivalences V) (pushout.inl i α) := (weakEquivalence_iff _).mp
    (HigherToposTheory.weakEquivalence_of_isPushout_of_cofibrant a)
  have : WeakEquivalence β' :=
    (weakEquivalence_iff _).mpr (of_precomp _ _ _ hw (by rw [a.inl_desc]; exact mem_weakEquivalences β))
  have : Cofibration (pushout.inr i α) := (cofibration_iff _).mpr
    ((cofibrations V).of_isPushout a.flip (mem_cofibrations i))
  let r := IsPushout.of_hasPushout i (j ≫ γ)
  let u := p.desc (pushout.inl i (j ≫ γ)) (γ ≫ pushout.inr i (j ≫ γ))
    (by exact r.w.trans (Category.assoc j γ _))
  have uLeft : b ≫ u = pushout.inl i (j ≫ γ) := p.inl_desc _ _ _
  have uRight : c ≫ u = γ ≫ pushout.inr i (j ≫ γ) := p.inr_desc _ _ _
  have ur : IsPushout c γ u (pushout.inr i (j ≫ γ)) :=
    (uLeft.symm ▸ r).of_top uRight p
  have : Cofibration c := (cofibration_iff _).mpr
    ((cofibrations V).of_isPushout p.flip (mem_cofibrations i))
  have hu : WeakEquivalence u := HigherToposTheory.weakEquivalence_of_isPushout_of_cofibrant ur
  let r' : IsPushout i (α ≫ j') (pushout.inl i (j ≫ γ)) (pushout.inr i (j ≫ γ)) := hj ▸ r
  let r'' := r'.flip.of_left' a.flip
  let v := r'.desc (β ≫ b') c' (by rw [← Category.assoc, hi, Category.assoc, q.w, Category.assoc])
  have vr : pushout.inr i (j ≫ γ) ≫ v = c' := r'.inr_desc _ _ _
  have vl : pushout.inl i (j ≫ γ) ≫ v = β ≫ b' := r'.inl_desc _ _ _
  let d := a.flip.desc (j' ≫ pushout.inr i (j ≫ γ)) (pushout.inl i (j ≫ γ))
    (by rw [← Category.assoc, r'.w])
  have rd : IsPushout (pushout.inr i α) j' d (pushout.inr i (j ≫ γ)) := r''.flip
  have sq : d ≫ v = β' ≫ b' := by
    apply a.hom_ext
    · rw [a.flip.inr_desc_assoc, vl, a.inl_desc_assoc]
    · rw [a.flip.inl_desc_assoc, Category.assoc, vr, reassoc_of% β'right, q.w]
  have hv : WeakEquivalence v := under_weak rd q β' β'right v sq vr
  have eq : u ≫ v = δ := by
    apply p.hom_ext
    · rw [reassoc_of% uLeft, vl, hb]
    · rw [reassoc_of% uRight, vr, hc]
  exact eq ▸ (show WeakEquivalence (u ≫ v) by infer_instance)

end HigherToposTheory.EnrichedModel.WalkingWordGluing
