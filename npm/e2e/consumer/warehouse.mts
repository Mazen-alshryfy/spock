export class Warehouse {
  #free = 2;
  #held = 0;
  #dropCredit: boolean;

  constructor({ dropCredit = false } = {}) {
    this.#dropCredit = dropCredit;
  }

  reserve() {
    if (this.#free === 0) throw new Error("no free units");
    this.#free--;
    this.#held++;
  }

  cancel() {
    if (this.#held === 0) throw new Error("no reserved units");
    this.#held--;
    if (!this.#dropCredit) this.#free++;
  }

  snapshot() {
    return { free: this.#free, held: this.#held };
  }
}
