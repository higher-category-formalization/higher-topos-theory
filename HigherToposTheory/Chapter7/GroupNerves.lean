module

public import HigherToposTheory.Chapter7.OrdinaryGroupObjects
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# Nerves of groups

The case of sets in
[HTT Example 7.2.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=743) (April 9, 2017,
printed p. 725).

`IsSetGroupObject X` is the condition `IsOrdinaryGroupObject` read in sets: `X₀` has exactly
one element and every map `x ↦ (x|S, x|S′)` along the face maps `faceInclusion S`,
`faceInclusion S′`, for `[n] = S ∪ S′` and `S ∩ S′ = {s}`, is bijective.
`bijective_faceInclusion_iff` lets the face maps be replaced by any strictly monotone maps with
the same images.

* `groupNerve : GrpCat ⥤ SSet` sends a group `H` to the nerve of the one-object category
  `SingleObj H`. It is fully faithful (`groupNerveFullyFaithful`).
* `isSetGroupObject_nerve`, `isSetGroupObject_groupNerve`: the nerve of a group satisfies
  `IsSetGroupObject`. A simplex of the nerve is determined by its arrows `0 ⟶ i` up to a common
  right factor, and the two faces share the vertex `s`.
* Conversely, let `X` satisfy `IsSetGroupObject`. Its `1`-simplices form a group
  (`IsSetGroupObject.Carrier`): the product of two edges is the third edge of the `2`-simplex
  they span (`IsSetGroupObject.mul_spec`), and associativity comes from a `3`-simplex.
  `IsSetGroupObject.toNerve` sends a simplex to the chain of its edges, and is an isomorphism
  onto the nerve of this group (`IsSetGroupObject.groupNerveIso`). Maps between such simplicial
  sets are determined by, and are isomorphisms when bijective on, `1`-simplices
  (`IsSetGroupObject.hom_ext`, `IsSetGroupObject.isIso_of_bijective`).
* `essImage_groupNerve`: the essential image of `groupNerve` is `IsSetGroupObject`. The condition
  is closed under isomorphisms, and implies Mathlib's `IsStrictSegal`
  (`IsSetGroupObject.isStrictSegal`).
* `groupNerveSimplexEquiv H n : (groupNerve.obj H) _⦋n⦌ ≃ (Fin n → H)` reads an `n`-simplex
  off its consecutive arrows, naturally in `H` (`groupNerveSimplexEquiv_naturality`);
  `groupNerveOneIso` identifies `1`-simplices with elements.

Universe scope: `H : GrpCat.{u}` and `X : SSet.{u}`.
-/

public section

open CategoryTheory Opposite Simplicial SimplexCategory

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The nerve of a group -/

/-- The nerve of the one-object category `SingleObj H` of a group `H`. -/
@[expose] def groupNerve : GrpCat.{u} ⥤ SSet.{u} where
  obj H := nerve (SingleObj H)
  map f := nerveMap (SingleObj.mapHom _ _ f.hom)

/-- A simplicial set satisfying the ordinary group object condition in sets: `X₀` is a
singleton and every map `x ↦ (x|S, x|S′)` along face maps, for `[n] = S ∪ S′` and
`S ∩ S′ = {s}`, is bijective. -/
@[expose] def IsSetGroupObject (X : SSet.{u}) : Prop :=
  Nonempty (Unique (X _⦋0⦌)) ∧
    ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
      S ∩ T = {s} → ∀ (hS : S.Nonempty) (hT : T.Nonempty), Function.Bijective
        (fun x : X _⦋n⦌ ↦ (X.map (faceInclusion S hS).op x, X.map (faceInclusion T hT).op x))

section Potentials

variable {H : Type u} [Group H] {m : ℕ}

/-- The arrows `0 ⟶ i` of a simplex of the nerve of a group. -/
private def pot (F : (nerve (SingleObj H)) _⦋m⦌) (i : Fin (m + 1)) : H :=
  F.map (homOfLE (Fin.zero_le i))

private theorem map_eq_pot (F : (nerve (SingleObj H)) _⦋m⦌) {i j : Fin (m + 1)}
    (f : i ⟶ j) : (F.map f : H) = pot F j * (pot F i)⁻¹ := by
  have h := F.map_comp (homOfLE (Fin.zero_le i)) f
  rw [Subsingleton.elim (homOfLE (Fin.zero_le i) ≫ f) (homOfLE (Fin.zero_le j)),
    SingleObj.comp_as_mul] at h
  change pot F j = (F.map f : H) * pot F i at h
  rw [h, mul_inv_cancel_right]

/-- The simplex of the nerve of a group with arrows `i ⟶ j` given by `p j * (p i)⁻¹`. -/
private def ofPot (p : Fin (m + 1) → H) : (nerve (SingleObj H)) _⦋m⦌ :=
  show ComposableArrows (SingleObj H) m from {
    obj _ := SingleObj.star H
    map {i j} _ := (p j * (p i)⁻¹ : H)
    map_id i := by
      change p i * (p i)⁻¹ = (1 : H)
      exact mul_inv_cancel (p i)
    map_comp {i j k} _ _ := by
      rw [SingleObj.comp_as_mul]
      change p k * (p i)⁻¹ = p k * (p j)⁻¹ * (p j * (p i)⁻¹)
      group }

private theorem ofPot_pot (F : (nerve (SingleObj H)) _⦋m⦌) : ofPot (pot F) = F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (map_eq_pot F f).symm

private theorem ofPot_eq_ofPot_iff (p q : Fin (m + 1) → H) :
    ofPot p = ofPot q ↔ ∃ c : H, ∀ i, p i = q i * c := by
  constructor
  · intro h
    refine ⟨(q 0)⁻¹ * p 0, fun i ↦ ?_⟩
    have e := CategoryTheory.Functor.congr_hom h (homOfLE (Fin.zero_le i))
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
    change p i * (p 0)⁻¹ = q i * (q 0)⁻¹ at e
    rw [← mul_assoc, ← e, inv_mul_cancel_right]
  · rintro ⟨c, hc⟩
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j _ ↦ ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change p j * (p i)⁻¹ = q j * (q i)⁻¹
    rw [hc, hc]
    group

private theorem map_ofPot {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋m⦌) (p : Fin (m + 1) → H) :
    (nerve (SingleObj H)).map θ.op (ofPot p) = ofPot (p ∘ θ.toOrderHom) :=
  rfl

end Potentials

/-- `faceInclusion D` hits exactly the elements of `D`. -/
theorem mem_iff_exists_faceInclusion {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (i : Fin (n + 1)) : i ∈ D ↔ ∃ k, (faceInclusion D hD).toOrderHom k = i := by
  have hc : D.card = D.card - 1 + 1 := by have := Finset.card_pos.2 hD; omega
  constructor
  · intro hi
    have hr : i ∈ Set.range ⇑(D.orderEmbOfFin hc) := by
      rw [Finset.range_orderEmbOfFin D hc]
      exact hi
    obtain ⟨k, hk⟩ := hr
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact D.orderEmbOfFin_mem hc k

/-- `faceInclusion D` is injective. -/
theorem faceInclusion_injective {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty) :
    Function.Injective (faceInclusion D hD).toOrderHom :=
  (D.orderEmbOfFin (by have := Finset.card_pos.2 hD; omega)).injective

private instance (H : Type u) [Group H] : Unique (ComposableArrows (SingleObj H) 0) where
  default := ofPot fun _ ↦ 1
  uniq _ := ComposableArrows.ext₀ rfl

/-- The nerve of a group satisfies the ordinary group object condition in sets. -/
theorem isSetGroupObject_nerve (H : Type u) [Group H] : IsSetGroupObject (nerve (SingleObj H)) := by
  refine ⟨⟨inferInstanceAs (Unique (ComposableArrows (SingleObj H) 0))⟩,
    fun n S T s hU hI hS hT ↦ ?_⟩
  have hsS : s ∈ S := (Finset.mem_inter.1 (hI ▸ Finset.mem_singleton_self s)).1
  have hsT : s ∈ T := (Finset.mem_inter.1 (hI ▸ Finset.mem_singleton_self s)).2
  obtain ⟨a, ha⟩ := (mem_iff_exists_faceInclusion S hS s).1 hsS
  obtain ⟨b, hb⟩ := (mem_iff_exists_faceInclusion T hT s).1 hsT
  constructor
  · intro F G hFG
    obtain ⟨p, rfl⟩ : ∃ p, ofPot p = F := ⟨_, ofPot_pot F⟩
    obtain ⟨q, rfl⟩ : ∃ q, ofPot q = G := ⟨_, ofPot_pot G⟩
    simp only [Prod.mk.injEq, map_ofPot, ofPot_eq_ofPot_iff] at hFG
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hFG
    have hcd : c = d := by
      have h1 := hc a
      have h2 := hd b
      simp only [Function.comp_apply, ha, hb] at h1 h2
      exact mul_left_cancel (h1.symm.trans h2)
    subst hcd
    rw [ofPot_eq_ofPot_iff]
    refine ⟨c, fun i ↦ ?_⟩
    rcases Finset.mem_union.1 (hU ▸ Finset.mem_univ i) with hi | hi
    · obtain ⟨k, rfl⟩ := (mem_iff_exists_faceInclusion S hS i).1 hi
      exact hc k
    · obtain ⟨k, rfl⟩ := (mem_iff_exists_faceInclusion T hT i).1 hi
      exact hd k
  · rintro ⟨F₁, F₂⟩
    obtain ⟨q₁, rfl⟩ : ∃ q, ofPot q = F₁ := ⟨_, ofPot_pot F₁⟩
    obtain ⟨q₂, rfl⟩ : ∃ q, ofPot q = F₂ := ⟨_, ofPot_pot F₂⟩
    classical
    let p : Fin (n + 1) → H := fun i ↦
      if i ∈ S then q₁ (Function.invFun (faceInclusion S hS).toOrderHom i) * (q₁ a)⁻¹
      else q₂ (Function.invFun (faceInclusion T hT).toOrderHom i) * (q₂ b)⁻¹
    refine ⟨ofPot p, ?_⟩
    simp only [map_ofPot, Prod.mk.injEq, ofPot_eq_ofPot_iff]
    constructor
    · refine ⟨(q₁ a)⁻¹, fun k ↦ ?_⟩
      have hk : (faceInclusion S hS).toOrderHom k ∈ S :=
        (mem_iff_exists_faceInclusion S hS _).2 ⟨k, rfl⟩
      simp only [Function.comp_apply, p, hk, ↓reduceIte,
        Function.leftInverse_invFun (faceInclusion_injective S hS) k]
    · refine ⟨(q₂ b)⁻¹, fun k ↦ ?_⟩
      by_cases hk : (faceInclusion T hT).toOrderHom k ∈ S
      · have hks : (faceInclusion T hT).toOrderHom k = s := by
          have : (faceInclusion T hT).toOrderHom k ∈ S ∩ T :=
            Finset.mem_inter.2 ⟨hk, (mem_iff_exists_faceInclusion T hT _).2 ⟨k, rfl⟩⟩
          rw [hI] at this
          exact Finset.mem_singleton.1 this
        have hkb : k = b := faceInclusion_injective T hT (hks.trans hb.symm)
        subst hkb
        have ha' : Function.invFun (faceInclusion S hS).toOrderHom s = a :=
          ha ▸ Function.leftInverse_invFun (faceInclusion_injective S hS) a
        simp only [Function.comp_apply, p, hks, hsS, ↓reduceIte, ha', mul_inv_cancel]
      · simp only [Function.comp_apply, p, hk, ↓reduceIte,
          Function.leftInverse_invFun (faceInclusion_injective T hT) k]

/-! ### Fans along arbitrary face maps -/

private theorem eq_faceInclusion {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (f : ⦋D.card - 1⦌ ⟶ ⦋n⦌) (hf : StrictMono f.toOrderHom) (hfD : ∀ k, f.toOrderHom k ∈ D) :
    f = faceInclusion D hD :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (Finset.orderEmbOfFin_unique
      (show D.card = D.card - 1 + 1 by have := Finset.card_pos.2 hD; omega) hfD hf))

private theorem eq_card_sub_one {n c : ℕ} (e : ⦋c⦌ ⟶ ⦋n⦌) (he : StrictMono e.toOrderHom)
    (D : Finset (Fin (n + 1))) (hD : ∀ i, i ∈ D ↔ ∃ k, e.toOrderHom k = i) : c = D.card - 1 := by
  have h : D = Finset.univ.image e.toOrderHom := by
    ext i
    simp only [hD, Finset.mem_image, Finset.mem_univ, true_and]
  rw [h, Finset.card_image_of_injective _ he.injective, Finset.card_univ, Fintype.card_fin]
  rfl

/-- The fan along the face maps of `S` and `S′` is bijective exactly when the fan along any
strictly monotone maps `f : [a] ⟶ [n]`, `g : [b] ⟶ [n]` with images `S` and `S′` is. -/
theorem bijective_faceInclusion_iff {X : SSet.{u}} {n a b : ℕ} (S T : Finset (Fin (n + 1)))
    (hS : S.Nonempty) (hT : T.Nonempty) (f : ⦋a⦌ ⟶ ⦋n⦌) (g : ⦋b⦌ ⟶ ⦋n⦌)
    (hf : StrictMono f.toOrderHom) (hg : StrictMono g.toOrderHom)
    (hfS : ∀ i, i ∈ S ↔ ∃ k, f.toOrderHom k = i) (hgT : ∀ i, i ∈ T ↔ ∃ k, g.toOrderHom k = i) :
    Function.Bijective
        (fun x : X _⦋n⦌ ↦ (X.map (faceInclusion S hS).op x, X.map (faceInclusion T hT).op x)) ↔
      Function.Bijective (fun x : X _⦋n⦌ ↦ (X.map f.op x, X.map g.op x)) := by
  obtain rfl := eq_card_sub_one f hf S hfS
  obtain rfl := eq_card_sub_one g hg T hgT
  obtain rfl := eq_faceInclusion S hS f hf fun k ↦ (hfS _).2 ⟨k, rfl⟩
  obtain rfl := eq_faceInclusion T hT g hg fun k ↦ (hgT _).2 ⟨k, rfl⟩
  rfl

/-- The condition of `IsSetGroupObject` for fans along any strictly monotone maps
`f : [a] ⟶ [n]`, `g : [b] ⟶ [n]` with images `S` and `S′`. -/
theorem IsSetGroupObject.bijective {X : SSet.{u}} (hX : IsSetGroupObject X) {n a b : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (hU : S ∪ T = Finset.univ)
    (hI : S ∩ T = {s}) (f : ⦋a⦌ ⟶ ⦋n⦌) (g : ⦋b⦌ ⟶ ⦋n⦌) (hf : StrictMono f.toOrderHom)
    (hg : StrictMono g.toOrderHom) (hfS : ∀ i, i ∈ S ↔ ∃ k, f.toOrderHom k = i)
    (hgT : ∀ i, i ∈ T ↔ ∃ k, g.toOrderHom k = i) :
    Function.Bijective (fun x : X _⦋n⦌ ↦ (X.map f.op x, X.map g.op x)) := by
  have hS : S.Nonempty := ⟨s, (Finset.mem_inter.1 (hI ▸ Finset.mem_singleton_self s)).1⟩
  have hT : T.Nonempty := ⟨s, (Finset.mem_inter.1 (hI ▸ Finset.mem_singleton_self s)).2⟩
  exact (bijective_faceInclusion_iff S T hS hT f g hf hg hfS hgT).1 (hX.2 n S T s hU hI hS hT)

/-- The Segal fan `X_{n+1} → X₁ × X_n` along the first edge and the face `δ 0`. -/
theorem IsSetGroupObject.bijective_concat {X : SSet.{u}} (hX : IsSetGroupObject X) (n : ℕ) :
    Function.Bijective (fun x : X _⦋n + 1⦌ ↦ (X.map (mkOfSucc 0).op x, X.map (δ 0).op x)) := by
  refine hX.bijective {0, 1} (Finset.univ.erase 0) 1 ?_ ?_ _ _ ?_ ?_ ?_ ?_
  · ext i
    by_cases h : i = 0 <;> simp [h]
  · ext i
    by_cases h : i = 1
    · subst h
      simp
    · simp [h]
  · refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i
    simp
  · exact Fin.strictMono_succAbove 0
  · intro i
    constructor
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
  · intro i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    change i ≠ 0 ↔ ∃ k, Fin.succAbove 0 k = i
    simp only [Fin.succAbove_zero]
    exact Fin.exists_succ_eq.symm

/-- The fan `X₂ → X₁ × X₁` along the faces `δ 2` and `δ 1`, with common vertex `0`. -/
theorem IsSetGroupObject.bijective_inv {X : SSet.{u}} (hX : IsSetGroupObject X) :
    Function.Bijective (fun x : X _⦋2⦌ ↦ (X.map (δ 2).op x, X.map (δ 1).op x)) := by
  refine hX.bijective {0, 1} {0, 2} 0 (by decide) (by decide) _ _ ?_ ?_ ?_ ?_
  · exact Fin.strictMono_succAbove 2
  · exact Fin.strictMono_succAbove 1
  · decide
  · decide

namespace IsSetGroupObject

variable {X : SSet.{u}} (hX : IsSetGroupObject X)

private theorem map_map {a b c : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (x : X _⦋c⦌) :
    X.map f.op (X.map g.op x) = X.map (f ≫ g).op x := by
  rw [op_comp, Functor.map_comp_apply]

private theorem map_id' {a : ℕ} (x : X _⦋a⦌) : X.map (𝟙 ⦋a⦌).op x = x := by
  simp

private theorem subsingleton_zero (hX : IsSetGroupObject X) : Subsingleton (X _⦋0⦌) :=
  have := hX.1.some
  inferInstance

/-- The `1`-simplices of a simplicial set satisfying `IsSetGroupObject`; they carry the group
structure in which `2`-simplices witness products. -/
@[expose] def Carrier (_hX : IsSetGroupObject X) : Type u := X _⦋1⦌

private noncomputable def triEquiv : X _⦋2⦌ ≃ X _⦋1⦌ × X _⦋1⦌ :=
  Equiv.ofBijective _ (hX.bijective_concat 1)

private noncomputable def concatEquiv : X _⦋3⦌ ≃ X _⦋1⦌ × X _⦋2⦌ :=
  Equiv.ofBijective _ (hX.bijective_concat 2)

private noncomputable def invEquiv : X _⦋2⦌ ≃ X _⦋1⦌ × X _⦋1⦌ :=
  Equiv.ofBijective _ hX.bijective_inv

/-- The product `a * b`: the third edge of the `2`-simplex with first edge `b` and second
edge `a`. -/
noncomputable def mul (a b : X _⦋1⦌) : X _⦋1⦌ :=
  X.map (δ 1).op ((triEquiv hX).symm (b, a))

/-- The unit: the degenerate edge at the unique vertex. -/
noncomputable def one : X _⦋1⦌ :=
  X.map (σ 0).op (hX.1.some.default)

/-- The inverse of `a`: the second edge of the `2`-simplex with first edge `a` and degenerate
third edge. -/
noncomputable def inv (a : X _⦋1⦌) : X _⦋1⦌ :=
  X.map (δ 0).op ((invEquiv hX).symm (a, one hX))

/-- In every `2`-simplex the third edge is the product of the second and the first. -/
theorem mul_spec (x : X _⦋2⦌) :
    X.map (δ 1).op x = mul hX (X.map (δ 0).op x) (X.map (mkOfSucc 0).op x) := by
  unfold mul
  congr 1
  exact ((triEquiv hX).symm_apply_apply x).symm

private theorem eq_one (x : X _⦋1⦌) (y : X _⦋0⦌) (h : x = X.map (σ 0).op y) : x = one hX := by
  have := subsingleton_zero hX
  rw [h, one, Subsingleton.elim y]

/-- The degenerate edge is a left unit. -/
theorem one_mul' (a : X _⦋1⦌) : mul hX (one hX) a = a := by
  have h := mul_spec hX (X.map (σ 1).op a)
  rw [map_map, map_map, map_map, show (δ 1 ≫ σ 1 : ⦋1⦌ ⟶ ⦋1⦌) = 𝟙 _ by decide,
    show (mkOfSucc 0 ≫ σ 1 : ⦋1⦌ ⟶ ⦋1⦌) = 𝟙 _ by decide, map_id'] at h
  rw [eq_one hX (X.map (δ 0 ≫ σ 1).op a) (X.map (δ 0).op a)] at h
  · exact h.symm
  · rw [map_map, show (δ 0 ≫ σ 1 : ⦋1⦌ ⟶ ⦋1⦌) = σ 0 ≫ δ 0 by decide]

/-- `inv a` is a left inverse of `a`. -/
theorem inv_mul_cancel' (a : X _⦋1⦌) : mul hX (inv hX a) a = one hX := by
  have h := mul_spec hX ((invEquiv hX).symm (a, one hX))
  have e1 : X.map (δ 2).op ((invEquiv hX).symm (a, one hX)) = a :=
    congrArg Prod.fst ((invEquiv hX).apply_symm_apply (a, one hX))
  have e2 : X.map (δ 1).op ((invEquiv hX).symm (a, one hX)) = one hX :=
    congrArg Prod.snd ((invEquiv hX).apply_symm_apply (a, one hX))
  rw [show (mkOfSucc 0 : ⦋1⦌ ⟶ ⦋2⦌) = δ 2 by decide, e1, e2] at h
  exact h.symm

/-- The product of edges is associative, by the faces of a `3`-simplex. -/
theorem mul_assoc' (a b c : X _⦋1⦌) :
    mul hX (mul hX a b) c = mul hX a (mul hX b c) := by
  set τ := (triEquiv hX).symm (b, a) with hτ
  set x := (concatEquiv hX).symm (c, τ) with hx
  have eτ : X.map (mkOfSucc 0).op τ = b ∧ X.map (δ 0).op τ = a :=
    ⟨congrArg Prod.fst ((triEquiv hX).apply_symm_apply (b, a)),
      congrArg Prod.snd ((triEquiv hX).apply_symm_apply (b, a))⟩
  have ex : X.map (mkOfSucc 0).op x = c ∧ X.map (δ 0).op x = τ :=
    ⟨congrArg Prod.fst ((concatEquiv hX).apply_symm_apply (c, τ)),
      congrArg Prod.snd ((concatEquiv hX).apply_symm_apply (c, τ))⟩
  -- the edges of `x`
  have hab : X.map (δ 0 ≫ δ 2).op x = mul hX a b := by
    rw [show (δ 0 ≫ δ 2 : ⦋1⦌ ⟶ ⦋3⦌) = δ 1 ≫ δ 0 by decide, ← map_map, ex.2, mul_spec, eτ.1,
      eτ.2]
  have hbc : X.map (δ 1 ≫ δ 3).op x = mul hX b c := by
    rw [← map_map, mul_spec, map_map, map_map, show (δ 0 ≫ δ 3 : ⦋1⦌ ⟶ ⦋3⦌) =
      mkOfSucc 0 ≫ δ 0 by decide, ← map_map, ex.2, eτ.1, show (mkOfSucc 0 ≫ δ 3 : ⦋1⦌ ⟶ ⦋3⦌) =
      mkOfSucc 0 by decide, ex.1]
  have h1 := mul_spec hX (X.map (δ 2).op x)
  rw [map_map, map_map, map_map, hab, show (mkOfSucc 0 ≫ δ 2 : ⦋1⦌ ⟶ ⦋3⦌) = mkOfSucc 0 by decide,
    ex.1] at h1
  have ha : X.map (δ 0 ≫ δ 1).op x = a := by
    rw [show (δ 0 ≫ δ 1 : ⦋1⦌ ⟶ ⦋3⦌) = δ 0 ≫ δ 0 by decide, ← map_map, ex.2, eτ.2]
  have h2 := mul_spec hX (X.map (δ 1).op x)
  rw [map_map, map_map, map_map, show (mkOfSucc 0 ≫ δ 1 : ⦋1⦌ ⟶ ⦋3⦌) = δ 1 ≫ δ 3 by decide, hbc,
    ha, show (δ 1 ≫ δ 1 : ⦋1⦌ ⟶ ⦋3⦌) = δ 1 ≫ δ 2 by decide] at h2
  exact h1.symm.trans h2

/-- The group of `1`-simplices of a simplicial set satisfying `IsSetGroupObject`. -/
noncomputable instance : Group hX.Carrier :=
  letI : Mul hX.Carrier := ⟨IsSetGroupObject.mul hX⟩
  letI : One hX.Carrier := ⟨IsSetGroupObject.one hX⟩
  letI : Inv hX.Carrier := ⟨IsSetGroupObject.inv hX⟩
  Group.ofLeftAxioms (mul_assoc' hX) (one_mul' hX) (inv_mul_cancel' hX)

end IsSetGroupObject

/-! ### Maps between simplicial sets satisfying the condition -/

/-- Maps into a simplicial set satisfying `IsSetGroupObject` are determined by their values on
`1`-simplices. -/
theorem IsSetGroupObject.hom_ext {X Y : SSet.{u}} (hY : IsSetGroupObject Y) {f g : X ⟶ Y}
    (h : f.app (op ⦋1⦌) = g.app (op ⦋1⦌)) : f = g := by
  have key : ∀ n, f.app (op ⦋n⦌) = g.app (op ⦋n⦌) := by
    intro n
    induction n with
    | zero =>
      have := hY.1.some
      exact ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _
    | succ n ih =>
      refine ConcreteCategory.hom_ext _ _ fun x ↦ (hY.bijective_concat n).1 ?_
      simp only [Prod.mk.injEq]
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply,
        ← NatTrans.naturality_apply, h, ih]
      exact ⟨rfl, rfl⟩
  exact NatTrans.ext (funext fun Δ ↦ key Δ.unop.len)

/-- A map between simplicial sets satisfying `IsSetGroupObject` is an isomorphism as soon as it
is bijective on `1`-simplices. -/
theorem IsSetGroupObject.isIso_of_bijective {X Y : SSet.{u}} (hX : IsSetGroupObject X)
    (hY : IsSetGroupObject Y) (f : X ⟶ Y) (hf : Function.Bijective (f.app (op ⦋1⦌))) :
    IsIso f := by
  have key : ∀ n, Function.Bijective (f.app (op ⦋n⦌)) := by
    intro n
    induction n with
    | zero =>
      have := hX.1.some
      have := hY.1.some
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨default, Subsingleton.elim _ _⟩⟩
    | succ n ih =>
      have hc : (fun y : Y _⦋n + 1⦌ ↦ (Y.map (mkOfSucc 0).op y, Y.map (δ 0).op y)) ∘
          f.app (op ⦋n + 1⦌) = Prod.map (f.app (op ⦋1⦌)) (f.app (op ⦋n⦌)) ∘
          (fun x : X _⦋n + 1⦌ ↦ (X.map (mkOfSucc 0).op x, X.map (δ 0).op x)) := by
        funext x
        simp only [Function.comp_apply, Prod.map_apply]
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      have hb := (hf.prodMap ih).comp (hX.bijective_concat n)
      rw [← hc] at hb
      exact (Function.Bijective.of_comp_iff' (hY.bijective_concat n) _).1 hb
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ f fun Δ ↦ ?_
  exact (CategoryTheory.isIso_iff_bijective _).2 (key Δ.unop.len)

/-! ### Comparison with the nerve of the group of edges -/

namespace IsSetGroupObject

variable {X : SSet.{u}} (hX : IsSetGroupObject X)

/-- The simplex of the nerve of the group of edges whose arrows are the edges of `x`. -/
private def toNerveApp {n : ℕ} (x : X _⦋n⦌) : (nerve (SingleObj hX.Carrier)) _⦋n⦌ :=
  show ComposableArrows (SingleObj hX.Carrier) n from {
    obj _ := SingleObj.star _
    map {i j} f := (X.map (mkOfLe i j (leOfHom f)).op x : X _⦋1⦌)
    map_id i := by
      change X.map (mkOfLe i i _).op x = hX.one
      refine eq_one hX _ (X.map (const ⦋0⦌ ⦋n⦌ i).op x) ?_
      rw [map_map]
      exact congrArg (fun g ↦ X.map (Quiver.Hom.op g) x) (Hom.ext_one_left _ _)
    map_comp {i j k} f g := by
      change X.map (mkOfLe i k _).op x =
        hX.mul (X.map (mkOfLe j k _).op x) (X.map (mkOfLe i j _).op x)
      have h := hX.mul_spec (X.map (mkOfLeComp i j k (leOfHom f) (leOfHom g)).op x)
      rw [map_map, map_map, map_map,
        show (δ 1 ≫ mkOfLeComp i j k (leOfHom f) (leOfHom g) : ⦋1⦌ ⟶ ⦋n⦌) =
          mkOfLe i k (leOfHom (f ≫ g)) from Hom.ext_one_left _ _,
        show (δ 0 ≫ mkOfLeComp i j k (leOfHom f) (leOfHom g) : ⦋1⦌ ⟶ ⦋n⦌) =
          mkOfLe j k (leOfHom g) from Hom.ext_one_left _ _,
        show (mkOfSucc 0 ≫ mkOfLeComp i j k (leOfHom f) (leOfHom g) : ⦋1⦌ ⟶ ⦋n⦌) =
          mkOfLe i j (leOfHom f) from Hom.ext_one_left _ _] at h
      exact h }

private theorem toNerveApp_map {n : ℕ} (x : X _⦋n⦌) {i j : Fin (n + 1)} (f : i ⟶ j) :
    ((toNerveApp hX x : ComposableArrows (SingleObj hX.Carrier) n).map f : X _⦋1⦌) =
      X.map (mkOfLe i j (leOfHom f)).op x :=
  rfl

/-- The comparison map from `X` to the nerve of its group of edges, sending a simplex to the
chain of its edges. -/
def toNerve : X ⟶ nerve (SingleObj hX.Carrier) where
  app Δ := ↾fun x ↦ toNerveApp hX (n := Δ.unop.len) x
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j φ ↦ ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change X.map (mkOfLe i j _).op (X.map f x) =
      X.map (mkOfLe (f.unop.toOrderHom i) (f.unop.toOrderHom j) _).op x
    rw [← Functor.map_comp_apply]
    exact congrArg (fun g ↦ X.map g x) (Quiver.Hom.unop_inj (Hom.ext_one_left _ _))

/-- On `1`-simplices, `toNerve` is the identification of an edge with its arrow. -/
theorem toNerve_app_one (x : X _⦋1⦌) :
    (((hX.toNerve).app (op ⦋1⦌) x : ComposableArrows (SingleObj hX.Carrier) 1).map' 0 1 :
      X _⦋1⦌) = x := by
  change X.map (mkOfLe 0 1 _).op x = x
  rw [show (mkOfLe 0 1 (by decide) : ⦋1⦌ ⟶ ⦋1⦌) = 𝟙 _ by decide, map_id']

instance isIso_toNerve : IsIso hX.toNerve := by
  refine isIso_of_bijective hX (isSetGroupObject_nerve hX.Carrier) _ ⟨fun x y h ↦ ?_, fun F ↦ ?_⟩
  · have := congrArg (fun F : ComposableArrows (SingleObj hX.Carrier) 1 ↦ (F.map' 0 1 : X _⦋1⦌)) h
    simpa only [toNerve_app_one] using this
  · refine ⟨(F : ComposableArrows (SingleObj hX.Carrier) 1).map' 0 1, ?_⟩
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact toNerve_app_one hX _

/-- A simplicial set satisfying `IsSetGroupObject` is isomorphic to the nerve of its group of
edges. -/
def groupNerveIso : groupNerve.obj (GrpCat.of hX.Carrier) ≅ X :=
  (asIso hX.toNerve).symm

end IsSetGroupObject

/-! ### `groupNerve` is fully faithful, with essential image `IsSetGroupObject` -/

/-- The condition `IsSetGroupObject` is invariant under isomorphism. -/
theorem IsSetGroupObject.of_iso {X Y : SSet.{u}} (hX : IsSetGroupObject X) (e : X ≅ Y) :
    IsSetGroupObject Y := by
  have hb (Δ : SimplexCategoryᵒᵖ) : Function.Bijective (e.hom.app Δ) :=
    (CategoryTheory.isIso_iff_bijective _).1 inferInstance
  have hb' (Δ : SimplexCategoryᵒᵖ) : Function.Bijective (e.inv.app Δ) :=
    (CategoryTheory.isIso_iff_bijective _).1 inferInstance
  have := hX.1.some
  refine ⟨⟨(Equiv.ofBijective _ (hb' (op ⦋0⦌))).unique⟩, fun n S T s hU hI hS hT ↦ ?_⟩
  have hc : (fun y : Y _⦋n⦌ ↦ (Y.map (faceInclusion S hS).op y, Y.map (faceInclusion T hT).op y)) ∘
      e.hom.app (op ⦋n⦌) = Prod.map (e.hom.app _) (e.hom.app _) ∘
        (fun x : X _⦋n⦌ ↦ (X.map (faceInclusion S hS).op x, X.map (faceInclusion T hT).op x)) := by
    funext x
    simp only [Function.comp_apply, Prod.map_apply]
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  refine (Function.Bijective.of_comp_iff _ (hb (op ⦋n⦌))).1 ?_
  rw [hc]
  exact ((hb _).prodMap (hb _)).comp (hX.2 n S T s hU hI hS hT)

/-- `IsSetGroupObject` is closed under isomorphisms (`IsSetGroupObject.of_iso`). -/
instance isClosedUnderIsomorphisms_isSetGroupObject :
    ObjectProperty.IsClosedUnderIsomorphisms (IsSetGroupObject : ObjectProperty SSet.{u}) :=
  ⟨fun e hX ↦ hX.of_iso e⟩

/-- A simplicial set satisfying `IsSetGroupObject` is strict Segal (Mathlib's `IsStrictSegal`):
its simplices are determined by their spines. -/
theorem IsSetGroupObject.isStrictSegal {X : SSet.{u}} (hX : IsSetGroupObject X) :
    X.IsStrictSegal :=
  (SSet.StrictSegal.ofCore fun n ↦
    { concat x s _ := (Equiv.ofBijective _ (hX.bijective_concat n)).symm (x, s)
      map_mkOfSucc_zero_concat x s _ :=
        congrArg Prod.fst ((Equiv.ofBijective _ (hX.bijective_concat n)).apply_symm_apply (x, s))
      δ₀_concat x s _ :=
        congrArg Prod.snd ((Equiv.ofBijective _ (hX.bijective_concat n)).apply_symm_apply (x, s))
      injective h h₀ := (hX.bijective_concat n).1 (Prod.ext h h₀) }).isStrictSegal

/-- The nerve of a group satisfies `IsSetGroupObject`. -/
theorem isSetGroupObject_groupNerve (H : GrpCat.{u}) : IsSetGroupObject (groupNerve.obj H) :=
  isSetGroupObject_nerve H

/-- The essential image of `groupNerve` is `IsSetGroupObject`: a simplicial set is isomorphic to
the nerve of a group exactly when it satisfies the ordinary group object condition in sets. -/
theorem essImage_groupNerve : groupNerve.{u}.essImage = IsSetGroupObject := by
  ext X
  constructor
  · rintro ⟨H, ⟨e⟩⟩
    exact (isSetGroupObject_groupNerve H).of_iso e
  · intro hX
    exact ⟨_, ⟨hX.groupNerveIso⟩⟩

private theorem δ_one_map' {D : Type*} [Category* D] (z : ComposableArrows D 2) :
    (((nerve D).δ 1 z : ComposableArrows D 1).map' 0 1) = z.map' 0 1 ≫ z.map' 1 2 := by
  rw [← Functor.map_comp]
  rfl

/-- The arrow of a `1`-simplex of the nerve of a group. -/
private def nerveArrow {H : GrpCat.{u}} (w : (groupNerve.obj H) _⦋1⦌) : H :=
  ((w : ComposableArrows (SingleObj H) 1).map' 0 1 : H)

private theorem nerveArrow_δ_one {H : GrpCat.{u}} (w : (groupNerve.obj H) _⦋2⦌) :
    nerveArrow ((groupNerve.obj H).δ 1 w) =
      nerveArrow ((groupNerve.obj H).δ 0 w) * nerveArrow ((groupNerve.obj H).δ 2 w) :=
  δ_one_map' (D := SingleObj H) w

/-- The `1`-simplex of the nerve of a group with arrow `h`. -/
private def nerveMk₁ {H : GrpCat.{u}} (h : H) : (groupNerve.obj H) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star H) (X₁ := SingleObj.star H) h

/-- The group homomorphism underlying a map of nerves of groups: its value on the arrow of a
`1`-simplex. -/
private def homOfNerveMap {H H' : GrpCat.{u}} (φ : groupNerve.obj H ⟶ groupNerve.obj H') :
    H →* H' :=
  MonoidHom.mk' (fun h ↦ nerveArrow (φ.app (op ⦋1⦌) (nerveMk₁ h))) fun h k ↦ by
    let y : (groupNerve.obj H) _⦋2⦌ :=
      ComposableArrows.mk₂ (X₀ := SingleObj.star H) (X₁ := SingleObj.star H)
        (X₂ := SingleObj.star H) k h
    have e1 : nerveMk₁ (h * k) = (groupNerve.obj H).δ 1 y :=
      (nerve.δ₁_mk₂_eq (C := SingleObj H) (X₀ := SingleObj.star H) (X₁ := SingleObj.star H)
        (X₂ := SingleObj.star H) k h).symm
    have e0 : nerveMk₁ h = (groupNerve.obj H).δ 0 y :=
      (nerve.δ₀_mk₂_eq (C := SingleObj H) (X₀ := SingleObj.star H) (X₁ := SingleObj.star H)
        (X₂ := SingleObj.star H) k h).symm
    have e2 : nerveMk₁ k = (groupNerve.obj H).δ 2 y :=
      (nerve.δ₂_mk₂_eq (C := SingleObj H) (X₀ := SingleObj.star H) (X₁ := SingleObj.star H)
        (X₂ := SingleObj.star H) k h).symm
    simp only
    rw [e1, e0, e2, SSet.δ_naturality_apply, SSet.δ_naturality_apply, SSet.δ_naturality_apply]
    exact nerveArrow_δ_one _

private theorem groupNerve_map_homOfNerveMap {H H' : GrpCat.{u}}
    (φ : groupNerve.obj H ⟶ groupNerve.obj H') :
    groupNerve.map (GrpCat.ofHom (homOfNerveMap φ)) = φ := by
  refine (isSetGroupObject_groupNerve H').hom_ext ?_
  refine ConcreteCategory.hom_ext _ _ fun F ↦ ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hF : ComposableArrows.mk₁ (X₀ := SingleObj.star H) (X₁ := SingleObj.star H)
      ((F : ComposableArrows (SingleObj H) 1).map' 0 1) = F :=
    ComposableArrows.ext₁ rfl rfl (by simp)
  change nerveArrow (φ.app (op ⦋1⦌) (nerveMk₁ ((F : ComposableArrows (SingleObj H) 1).map' 0 1))) =
    _
  rw [nerveMk₁, hF]
  rfl

/-- `groupNerve` is fully faithful: maps of nerves of groups are the nerves of group
homomorphisms. -/
def groupNerveFullyFaithful : groupNerve.{u}.FullyFaithful where
  preimage φ := GrpCat.ofHom (homOfNerveMap φ)
  map_preimage φ := groupNerve_map_homOfNerveMap φ
  preimage_map {H H'} f := by
    ext h
    change (ComposableArrows.map' (C := SingleObj H') (n := 1)
      (ComposableArrows.mk₁ (X₀ := SingleObj.star H) (X₁ := SingleObj.star H) h ⋙
        SingleObj.mapHom H H' f.hom) 0 1 : H') = f h
    rfl

instance : groupNerve.{u}.Full := groupNerveFullyFaithful.full

instance : groupNerve.{u}.Faithful := groupNerveFullyFaithful.faithful

/-! ### Simplices of the nerve of a group -/

/-- An `n`-simplex of the nerve of a group is its sequence of consecutive arrows. -/
def groupNerveSimplexEquiv (H : GrpCat.{u}) (n : ℕ) : (groupNerve.obj H) _⦋n⦌ ≃ (Fin n → H) where
  toFun F i := ((F : ComposableArrows (SingleObj H) n).map' i.1 (i.1 + 1) (Nat.le_succ _) i.2 : H)
  invFun a := ComposableArrows.mkOfObjOfMapSucc (fun _ ↦ SingleObj.star H) a
  left_inv F := ComposableArrows.ext (fun _ ↦ rfl) fun i hi ↦ by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi
  right_inv a := funext fun i ↦ ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i.1 i.2

/-- `groupNerveSimplexEquiv` is natural in the group. -/
theorem groupNerveSimplexEquiv_naturality {H H' : GrpCat.{u}} (f : H ⟶ H') (n : ℕ)
    (F : (groupNerve.obj H) _⦋n⦌) :
    groupNerveSimplexEquiv H' n ((groupNerve.map f).app (op ⦋n⦌) F) =
      f ∘ groupNerveSimplexEquiv H n F := by
  funext i
  rfl

/-- The `1`-simplices of the nerve of a group are its elements, naturally in the group. -/
def groupNerveOneIso :
    groupNerve.{u} ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋1⦌) ≅ forget GrpCat.{u} :=
  NatIso.ofComponents
    (fun H ↦ Equiv.toIso ((groupNerveSimplexEquiv H 1).trans (Equiv.funUnique (Fin 1) H)))
    fun {H H'} f ↦ by
      refine ConcreteCategory.hom_ext _ _ fun F ↦ ?_
      change (Equiv.funUnique (Fin 1) H') (groupNerveSimplexEquiv H' 1
        ((groupNerve.map f).app (op ⦋1⦌) F)) = f ((Equiv.funUnique (Fin 1) H)
          (groupNerveSimplexEquiv H 1 F))
      rw [groupNerveSimplexEquiv_naturality]
      rfl

end

end HigherToposTheory
